module

public import SymPlGH.Even.Direct.Cut.CutGraphBaseFinal
public import SymPlGH.Evaluation.Odd.Record.Even.EvenDecoMemoSegs

/-!
# The labels read at the keys survive the elimination

Lemma 14.37 (letters carry the start variable of their strand; each segment refers to an interval of a ribbon, forward
or in reversed dual order; the forward replay of a recorded operation keeps the origin and the transported position of
every surviving old letter).

A label (a start of the decorated program) is **read by a reference** of a term when a letter of the decorated word of
one of its references, in the orientation of the reference, carries it (`RefLabel`); the members of the references play
no part, so a map of the members keeps the labels read (`refLabel_map`). A node of the oracle run and of the tracking
run **reads the labels of its keys** (`LabelSim`) when its two expressions agree, every port of its row has one member
per letter, and at every key the label of every end its origin reads is read by a reference of its oracle value.

The ports read the labels of their exposed ends (`PortSegLabels`, from the letters of the ports `portLetters_wOf`): the
decorated word of every port under members, one per letter, reads at every position the label of the exposed end
there (`refLabel_runSel_port`). So the reading of the labels is kept by the rotations (`labelSim_rotNodeW`: the cup and
the cap of a rotation read the exposed ends of the port), the caps (`labelSim_capNodeW`: the cap of a ribbon reads the
exposed ends of its two ports), the tensor products (`labelSim_tensorW`: an origin placed after variables reads the
same ends) and hence the steps of the elimination and its closure (`labelSim_closeC`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

namespace CutGraph

/-! ## Labels read by the references of a term -/

section Refs

variable {L : ExactFieldPresentation} {R : RecordDatum L} {G : Type}

/-- **A label read by a reference of a term**: a letter of the decorated word of one of its references, in the
orientation of the reference, carries it. -/
def RefLabel (P : DecoProgram) (σ : DecoSel R G) (ℓ : ℕ × ℕ) : Prop :=
  ∃ r ∈ σ.refs, ∃ u ∈ decoWordAt P r.1 r.2.2, u.2.1 = ℓ

/-- The references of a term with its members mapped are those of the term, their members mapped. -/
theorem refs_map {G' : Type} (f : G → G') : ∀ σ : DecoSel R G,
    (σ.map f).refs = σ.refs.map fun r => (r.1, f r.2.1, r.2.2)
  | .lit _ => rfl
  | .ref _ _ _ => rfl
  | .cat x y => by simp only [DecoSel.map, DecoSel.refs, refs_map f x, refs_map f y, List.map_append]
  | .dupRef _ _ _ _ => rfl

/-- **A map of the members keeps the labels read.** -/
theorem refLabel_map {G' : Type} {P : DecoProgram} (f : G → G') {σ : DecoSel R G} {ℓ : ℕ × ℕ} :
    RefLabel P (σ.map f) ℓ ↔ RefLabel P σ ℓ := by
  unfold RefLabel
  rw [refs_map]
  constructor
  · rintro ⟨r, hr, u, hu, hl⟩
    obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
    exact ⟨r', hr', u, hu, hl⟩
  · rintro ⟨r, hr, u, hu, hl⟩
    exact ⟨_, List.mem_map.mpr ⟨r, hr, rfl⟩, u, hu, hl⟩

/-- A label of the left part is a label of the concatenation. -/
theorem refLabel_cat_left {P : DecoProgram} {x y : DecoSel R G} {ℓ : ℕ × ℕ} (h : RefLabel P x ℓ) :
    RefLabel P (.cat x y) ℓ := by
  obtain ⟨r, hr, h⟩ := h
  exact ⟨r, List.mem_append_left _ hr, h⟩

/-- A label of the right part is a label of the concatenation. -/
theorem refLabel_cat_right {P : DecoProgram} {x y : DecoSel R G} {ℓ : ℕ × ℕ} (h : RefLabel P y ℓ) :
    RefLabel P (.cat x y) ℓ := by
  obtain ⟨r, hr, h⟩ := h
  exact ⟨r, List.mem_append_right _ hr, h⟩

/-- The references of the decorated word of a list of segments: one per segment, under its member. -/
theorem refs_segSel : ∀ (l : List (ℕ × Bool × Bool × ℕ)) (ms : List G),
    (segSel (R := R) l ms).refs = List.zipWith (fun s g => (s.1, g, s.2.1)) l ms
  | [], _ => rfl
  | _ :: _, [] => rfl
  | s :: l, m :: ms => by
      have ih := refs_segSel l ms
      simp only [segSel, List.zipWith_cons_cons, catSels, DecoSel.refs] at ih ⊢
      rw [ih]
      rfl

/-- **A segment of a list is read by a reference of the decorated word of the list** when the members cover it. -/
theorem refLabel_segSel {P : DecoProgram} {l : List (ℕ × Bool × Bool × ℕ)} {ms : List G}
    (hl : l.length ≤ ms.length) {s : ℕ × Bool × Bool × ℕ} (hs : s ∈ l) {ℓ : ℕ × ℕ}
    (h : ∃ u ∈ decoWordAt P s.1 s.2.1, u.2.1 = ℓ) : RefLabel P (segSel (R := R) l ms) ℓ := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs
  have hjm : j < ms.length := by omega
  refine ⟨(l[j].1, ms[j], l[j].2.1), ?_, h⟩
  rw [refs_segSel]
  have hz : j < (List.zipWith (fun s g => (s.1, g, s.2.1)) l ms).length := by
    rw [List.length_zipWith]
    omega
  have e : (List.zipWith (fun s g => (s.1, g, s.2.1)) l ms)[j]'hz = (l[j].1, ms[j], l[j].2.1) := by
    rw [List.getElem_zipWith]
  rw [← e]
  exact List.getElem_mem hz

end Refs

/-! ## The labels at the ports -/

section Ports

variable {L : ExactFieldPresentation} {R : RecordDatum L} (Dd : ReplayDeco) (p : MacroState)

/-- **The ports read the labels of their exposed ends** (Lemma 14.34): at every port of the state every segment is one
letter, and the decorated word of the segment at a position carries the label of the exposed end there. -/
def PortSegLabels : Prop :=
  ∀ q vk, portVertex p q = some vk → (Dd.portSegs p q).length = portLen p q ∧
    ∀ j < portLen p q, ∃ u ∈ decoWordAt (Dd.prog p) ((Dd.portSegs p q).getD j (0, false, false, 0)).1
      ((Dd.portSegs p q).getD j (0, false, false, 0)).2.1, u.2.1 = (endLetter Dd p (portEnd p q j)).2.1

/-- **The letters of the ports give their labels**, at values carrying the starts of the program at the ends. -/
theorem portSegLabels_of_portLetters {v : CEnd → CutVal R} (hPL : PortLetters Dd p v)
    (hv : ∀ e, (v e).2.1 = (endLetter Dd p e).2.1) : PortSegLabels Dd p := by
  intro q vk hq
  obtain ⟨hlen, hlet⟩ := hPL q vk hq
  refine ⟨hlen, fun j hj => ?_⟩
  rw [hlet j hj]
  exact ⟨_, List.mem_singleton_self _, hv (portEnd p q j)⟩

variable {Dd p}

/-- **The ends read at a port are its exposed ends.** -/
theorem mem_portItems {q : ℕ × Bool} {d : Bool} {g : AccTerm} {e : CEnd} {d' : Bool} {g' : AccTerm}
    (h : ReadItem.letter e d' g' ∈ (portItems p q d g : List (ReadItem R))) :
    ∃ vk, portVertex p q = some vk ∧ ∃ j < portLen p q, e = portEnd p q j := by
  unfold portItems at h
  split at h
  · rename_i vk hq
    obtain ⟨j, hj, hjeq⟩ := List.mem_map.mp h
    simp only [ReadItem.letter.injEq] at hjeq
    refine ⟨vk, hq, j, List.mem_range.mp hj, ?_⟩
    rw [← hjeq.1]
    simp [portEnd, hq]
  · simp at h

/-- The ends read at a port do not depend on the prefix under which they are read. -/
theorem mem_portItems_prefix {q : ℕ × Bool} {d : Bool} {g : AccTerm} {e : CEnd} {d' : Bool} {g' : AccTerm}
    (h : ReadItem.letter e d' g' ∈ (portItems p q d g : List (ReadItem R))) (g'' : AccTerm) :
    ReadItem.letter e d' g'' ∈ (portItems p q d g'' : List (ReadItem R)) := by
  unfold portItems at h ⊢
  split at h
  · obtain ⟨j, hj, hjeq⟩ := List.mem_map.mp h
    simp only [ReadItem.letter.injEq] at hjeq
    obtain ⟨h1, h2, -⟩ := hjeq
    exact List.mem_map.mpr ⟨j, hj, by rw [← h1, ← h2]⟩
  · simp at h

/-- **The decorated word of a port under members, one per letter, reads the label of every exposed end.** -/
theorem refLabel_runSel_port (hPS : PortSegLabels Dd p) {q : ℕ × Bool} {vk : ℕ × ℕ}
    (hq : portVertex p q = some vk) {ms : List AccTerm} (hl : ms.length = portLen p q) {j : ℕ}
    (hj : j < portLen p q) :
    RefLabel (Dd.prog p) (runSel (R := R) (Dd.segsOf p) q ms) (endLetter Dd p (portEnd p q j)).2.1 := by
  obtain ⟨hlen, hlab⟩ := hPS q vk hq
  rw [show Dd.segsOf p = fun e => segPairs (Dd.segsAt p (Dd.addrOf p e)) from rfl, runSel_eq_segSel]
  have hjs : j < (Dd.portSegs p q).length := by rw [hlen]; exact hj
  have h := hlab j hj
  rw [List.getD_eq_getElem _ _ hjs] at h
  exact refLabel_segSel (by rw [hl, ← hlen]) (List.getElem_mem hjs) h

/-- **The cup and the cap of a rotation read the labels of the exposed ends of the port.** -/
theorem refLabel_rotRead (hPS : PortSegLabels Dd p) {q : ℕ × Bool} {ms : List AccTerm}
    (hl : ms.length = portLen p q) (σ0 : DecoSel R AccTerm) (P : AccTerm) :
    ∀ e d g, ReadItem.letter e d g ∈ ((portItems p q true P).reverse ++ portItems p q false P : List (ReadItem R)) →
      RefLabel (Dd.prog p) (DecoSel.cat σ0 (runSel (Dd.segsOf p) q ms)) (endLetter Dd p e).2.1 := by
  intro e d g he
  have he' : ∃ vk, portVertex p q = some vk ∧ ∃ j < portLen p q, e = portEnd p q j := by
    rcases List.mem_append.mp he with he | he
    · exact mem_portItems (List.mem_reverse.mp he)
    · exact mem_portItems he
  obtain ⟨vk, hq, j, hj, rfl⟩ := he'
  exact refLabel_cat_right (refLabel_runSel_port hPS hq hl hj)

end Ports

/-! ## The reading of the labels by a node -/

section Sim

variable {L : ExactFieldPresentation} {R : RecordDatum L}
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (Dd : ReplayDeco)
  (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (rail : Letter → Bool)
  (p : MacroState)

/-- **A node of the oracle run and the tracking run reads the labels of its keys**: one expression, one member per
letter at every port of its row, and at every key the label of every end its origin reads is read by a reference of
its oracle value. -/
structure LabelSim (row : List (ℕ × Bool)) (xW : NodeW R) (xK : NodeKt R) : Prop where
  expr : xW.1 = xK.1
  lenW : xW.2.1.length = row.length
  runs : ∀ m < row.length, (xW.2.1.getD m []).length = portLen p (row.getD m (0, false))
  turns : List.Forall₂ (fun (tW : ℕ × DecoSel R AccTerm) (tK : ℕ × KeyOrigin) => tW.1 = tK.1 ∧
      ∀ e d g, ReadItem.letter e d g ∈ originRead X NT Dd hpos transportLabel coreOf rail p tK.2 →
        RefLabel (Dd.prog p) tW.2 (endLetter Dd p e).2.1) xW.2.2.1 xK.2.2.1

variable {X NT Dd hpos transportLabel coreOf rail p} in
/-- **An origin placed after variables reads the ends of the origin**, under shifted prefixes. -/
theorem mem_originRead_shift {n : ℕ} {o : KeyOrigin} {e : CEnd} {d : Bool} {g : AccTerm}
    (h : ReadItem.letter e d g ∈ originRead X NT Dd hpos transportLabel coreOf rail p (o.shift n)) :
    ∃ g', ReadItem.letter e d g' ∈ originRead X NT Dd hpos transportLabel coreOf rail p o := by
  cases o with
  | word v k => exact ⟨g, h⟩
  | rotCup q P =>
      simp only [KeyOrigin.shift, originRead, List.mem_append, List.mem_reverse] at h ⊢
      rcases h with h | h
      · exact ⟨P, Or.inl (mem_portItems_prefix h P)⟩
      · exact ⟨P, Or.inr (mem_portItems_prefix h P)⟩
  | rotCap q P =>
      simp only [KeyOrigin.shift, originRead, List.mem_append, List.mem_reverse] at h ⊢
      rcases h with h | h
      · exact ⟨P, Or.inl (mem_portItems_prefix h P)⟩
      · exact ⟨P, Or.inr (mem_portItems_prefix h P)⟩
  | ribCap q0 P0 q1 P1 =>
      simp only [KeyOrigin.shift, originRead, List.mem_append] at h ⊢
      rcases h with h | h
      · exact ⟨P0, Or.inl (mem_portItems_prefix h P0)⟩
      · exact ⟨P1, Or.inr (mem_portItems_prefix h P1)⟩

/-- **The rotation of a node keeps the reading of the labels** (Lemmas 14.23 and 14.37): the cup and the cap of the
rotation read the exposed ends of the moved port, whose words are those of the port under one member per letter. -/
theorem labelSim_rotNodeW (hPS : PortSegLabels Dd p) (e0 : ℕ) (addr : ℕ → ℕ) {q : ℕ × Bool}
    {row : List (ℕ × Bool)} {xW : NodeW R} {xK : NodeKt R}
    (h : LabelSim X NT Dd hpos transportLabel coreOf rail p (q :: row) xW xK) :
    LabelSim X NT Dd hpos transportLabel coreOf rail p (row ++ [q])
      (rotNodeW (Dd.segsOf p) e0 addr q row xW) (rotNodeKt e0 addr q row xK) := by
  obtain ⟨cW, mssW, tW, crW⟩ := xW
  obtain ⟨cK, PsK, tK, crK, offK⟩ := xK
  obtain ⟨hexpr, hlenW, hruns, hturns⟩ := h
  dsimp only at hexpr hlenW hruns hturns
  subst hexpr
  obtain ⟨ms, rest, rfl⟩ : ∃ ms rest, mssW = ms :: rest := by
    cases mssW with
    | nil => simp at hlenW
    | cons ms rest => exact ⟨ms, rest, rfl⟩
  simp only [List.length_cons, Nat.add_right_cancel_iff] at hlenW
  have hms : ms.length = portLen p q := by simpa using hruns 0 (by simp)
  have hWs : (ms.map fun a => AccTerm.mul (.inv (rootTerm cW 0)) a).length = portLen p q := by
    rw [List.length_map, hms]
  refine ⟨rfl, by simp [rotNodeW, hlenW], ?_, ?_⟩
  · intro m hm
    simp only [rotNodeW, List.tail_cons, List.headD_cons]
    simp only [List.length_append, List.length_singleton] at hm
    rcases Nat.lt_or_ge m row.length with h | h
    · rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ h]
      simpa using hruns (m + 1) (by simp; omega)
    · have e : m = row.length := by omega
      subst e
      rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ le_rfl, hlenW]
      simpa using hms
  · simp only [rotNodeW, rotNodeKt, List.headD_cons]
    refine List.rel_append (List.rel_append (List.Forall₂.cons ⟨rfl, ?cup⟩ List.Forall₂.nil) ?mid)
      (List.Forall₂.cons ⟨rfl, ?cap⟩ List.Forall₂.nil)
    case cup =>
      intro e d g he
      simp only [originRead] at he
      exact refLabel_rotRead hPS hWs _ _ e d g he
    case mid =>
      rw [shiftTurns, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      exact hturns.imp fun a b hab => ⟨by simp [hab.1], fun e d g he => (refLabel_map _).mpr (hab.2 e d g he)⟩
    case cap =>
      intro e d g he
      simp only [originRead] at he
      exact refLabel_rotRead hPS hms _ _ e d g he

/-- **The rotations of a node keep the reading of the labels.** -/
theorem labelSim_rotKW (hPS : PortSegLabels Dd p) (e0 : ℕ) (addr : ℕ → ℕ) :
    ∀ (k : ℕ) (row : List (ℕ × Bool)) (xW : NodeW R) (xK : NodeKt R),
      LabelSim X NT Dd hpos transportLabel coreOf rail p row xW xK →
      LabelSim X NT Dd hpos transportLabel coreOf rail p (rotKW (Dd.segsOf p) e0 addr k (row, xW)).1
        (rotKW (Dd.segsOf p) e0 addr k (row, xW)).2 (rotKKt e0 addr k (row, xK)).2
  | 0, _, _, _, h => h
  | _ + 1, [], _, _, h => h
  | k + 1, q :: row, xW, xK, h => by
      simp only [rotKW, rotKKt]
      exact labelSim_rotKW hPS e0 addr k (row ++ [q]) _ _
        (labelSim_rotNodeW X NT Dd hpos transportLabel coreOf rail p hPS e0 addr h)

/-- **The tensor product of two nodes keeps the reading of the labels**, the second placed after the word nodes and
the variables of the first. -/
theorem labelSim_tensorW {rowx rowy : List (ℕ × Bool)} {xW yW : NodeW R} {xK yK : NodeKt R}
    (hx : LabelSim X NT Dd hpos transportLabel coreOf rail p rowx xW xK)
    (hy : LabelSim X NT Dd hpos transportLabel coreOf rail p rowy yW yK) :
    LabelSim X NT Dd hpos transportLabel coreOf rail p (rowx ++ rowy) (tensorW xW yW) (tensorKt xK yK) := by
  obtain ⟨cx, mx, tx, crx⟩ := xW
  obtain ⟨cxK, Px, tKx, crKx, offx⟩ := xK
  obtain ⟨cy, my, ty, cry⟩ := yW
  obtain ⟨cyK, Py, tKy, crKy, offy⟩ := yK
  obtain ⟨hxe, hxl, hxr, hxt⟩ := hx
  obtain ⟨hye, hyl, hyr, hyt⟩ := hy
  dsimp only at hxe hxl hxr hxt hye hyl hyr hyt
  subst hxe hye
  refine ⟨rfl, by simp [tensorW, hxl, hyl], ?_, ?_⟩
  · intro m hm
    simp only [tensorW]
    rcases Nat.lt_or_ge m rowx.length with h | h
    · rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ h]
      exact hxr m h
    · rw [List.getD_append_right _ _ _ _ (by omega), hxl, getD_map_map, List.length_map,
        List.getD_append_right _ _ _ _ h]
      exact hyr (m - rowx.length) (by simp at hm; omega)
  · simp only [tensorW, tensorKt]
    refine List.rel_append hxt ?_
    rw [shiftTurns, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    refine hyt.imp fun a b hab => ⟨by simp [hab.1], fun e d g he => ?_⟩
    rw [refLabel_map]
    obtain ⟨g', hg'⟩ := mem_originRead_shift he
    exact hab.2 e d g' hg'

/-- **The cap of the first two ports of a node keeps the reading of the labels** (Lemma 14.34): the members of the node
are substituted, which keeps the references, and the cap of the ribbon reads the exposed ends of its two ports, whose
words are those of the two ports under one member per letter. -/
theorem labelSim_capNodeW (hPS : PortSegLabels Dd p) (e0 : ℕ) (addr : ℕ → ℕ) (ent : ℕ × Bool → List Bool)
    {q0 p' : ℕ × Bool} (hq0e : q0 = (p'.1, !p'.2)) {row : List (ℕ × Bool)} {xW : NodeW R} {xK : NodeKt R}
    (h : LabelSim X NT Dd hpos transportLabel coreOf rail p (q0 :: p' :: row) xW xK) :
    LabelSim X NT Dd hpos transportLabel coreOf rail p row
      (capNodeW (Dd.segsOf p) e0 addr ent p' row xW) (capNodeKt NT Dd p e0 addr p' row xK) := by
  subst hq0e
  obtain ⟨cW, mssW, tW, crW⟩ := xW
  obtain ⟨cK, PsK, tK, crK, offK⟩ := xK
  obtain ⟨hexpr, hlenW, hruns, hturns⟩ := h
  dsimp only at hexpr hlenW hruns hturns
  subst hexpr
  obtain ⟨ms0, ms1, rest, rfl⟩ : ∃ ms0 ms1 rest, mssW = ms0 :: ms1 :: rest := by
    rcases mssW with _ | ⟨ms0, _ | ⟨ms1, rest⟩⟩
    · simp at hlenW
    · simp at hlenW
    · exact ⟨ms0, ms1, rest, rfl⟩
  simp only [List.length_cons, Nat.add_right_cancel_iff] at hlenW
  have hl0 : ms0.length = portLen p (p'.1, !p'.2) := by simpa using hruns 0 (by simp)
  have hl1 : ms1.length = portLen p p' := by simpa using hruns 1 (by simp)
  refine ⟨rfl, by simp [capNodeW, substW, hlenW], ?_, ?_⟩
  · intro m hm
    simp only [capNodeW, substW, List.drop_succ_cons, List.drop_zero]
    rw [getD_map_map, List.length_map]
    simpa using hruns (m + 2) (by simp; omega)
  · simp only [capNodeW, capNodeKt, substW, List.headD_cons, List.drop_succ_cons, List.drop_zero]
    refine List.rel_append ?_ (List.Forall₂.cons ⟨rfl, fun e d g he => ?_⟩ List.Forall₂.nil)
    · rw [List.forall₂_map_left_iff]
      exact hturns.imp fun a b hab => ⟨hab.1, fun e d g he => (refLabel_map _).mpr (hab.2 e d g he)⟩
    · rw [refLabel_map]
      simp only [originRead, List.mem_append] at he
      rcases he with he | he
      · obtain ⟨vk, hq, j, hj, rfl⟩ := mem_portItems he
        exact refLabel_cat_left (refLabel_runSel_port hPS hq hl0 hj)
      · obtain ⟨vk, hq, j, hj, rfl⟩ := mem_portItems he
        exact refLabel_cat_right (refLabel_runSel_port hPS hq hl1 hj)

/-- **A fusion keeps the reading of the labels** (Lemmas 14.23 and 14.37): the two nodes are rotated, placed side by
side, rotated, and the ribbon is capped. -/
theorem labelSim_fuseC (hPS : PortSegLabels Dd p) (e0 : ℕ) (addr : ℕ → ℕ) (e : ℕ) (b : Bool)
    {x y : List (ℕ × Bool) × NodeC R} (hex : (e, b) ∈ x.1) (hey : (e, !b) ∈ y.1)
    (hx : LabelSim X NT Dd hpos transportLabel coreOf rail p x.1 x.2.1 x.2.2.2)
    (hy : LabelSim X NT Dd hpos transportLabel coreOf rail p y.1 y.2.1 y.2.2.2) :
    LabelSim X NT Dd hpos transportLabel coreOf rail p (fuseC NT Dd p (Dd.segsOf p) (Dd.entOf p) e0 addr e b x y).1
      (fuseC NT Dd p (Dd.segsOf p) (Dd.entOf p) e0 addr e b x y).2.1
      (fuseC NT Dd p (Dd.segsOf p) (Dd.entOf p) e0 addr e b x y).2.2.2 := by
  obtain ⟨rx, xW, xI, xK⟩ := x
  obtain ⟨ry, yW, yI, yK⟩ := y
  dsimp only at hex hey hx hy ⊢
  have h1 := labelSim_rotKW X NT Dd hpos transportLabel coreOf rail p hPS e0 addr (rx.idxOf (e, b) + 1) rx xW xK hx
  have h2 := labelSim_rotKW X NT Dd hpos transportLabel coreOf rail p hPS e0 addr (ry.idxOf (e, !b)) ry yW yK hy
  rw [rotKW_fst] at h1 h2
  have h3 := labelSim_tensorW X NT Dd hpos transportLabel coreOf rail p h1 h2
  have h4 := labelSim_rotKW X NT Dd hpos transportLabel coreOf rail p hPS e0 addr
    ((rx.rotate (rx.idxOf (e, b) + 1)).length - 1) _ _ _ h3
  rw [rotKW_fst, fuse_row hex hey] at h4
  simp only [fuseC, fuseNodesW, fuseNodesKt, rotKW_fst, rotKKt_fst]
  rw [fuse_row hex hey]
  exact labelSim_capNodeW X NT Dd hpos transportLabel coreOf rail p hPS e0 addr (Dd.entOf p) (q0 := (e, b))
    (p' := (e, !b)) (by simp) h4

/-- **The cap of a loop keeps the reading of the labels**: the node is rotated and the ribbon is capped. -/
theorem labelSim_capLoopC (hPS : PortSegLabels Dd p) (e0 : ℕ) (addr : ℕ → ℕ) (e : ℕ) (b : Bool)
    {x : List (ℕ × Bool) × NodeC R} {rest : List (ℕ × Bool)}
    (hrot : x.1.rotate (x.1.idxOf (e, b)) = (e, b) :: (e, !b) :: rest)
    (hx : LabelSim X NT Dd hpos transportLabel coreOf rail p x.1 x.2.1 x.2.2.2) :
    LabelSim X NT Dd hpos transportLabel coreOf rail p (capLoopC NT Dd p (Dd.segsOf p) (Dd.entOf p) e0 addr e b x).1
      (capLoopC NT Dd p (Dd.segsOf p) (Dd.entOf p) e0 addr e b x).2.1
      (capLoopC NT Dd p (Dd.segsOf p) (Dd.entOf p) e0 addr e b x).2.2.2 := by
  obtain ⟨rx, xW, xI, xK⟩ := x
  dsimp only at hrot hx ⊢
  have h1 := labelSim_rotKW X NT Dd hpos transportLabel coreOf rail p hPS e0 addr (rx.idxOf (e, b)) rx xW xK hx
  rw [rotKW_fst, hrot] at h1
  simp only [capLoopC, capLoopW, capLoopKt, rotKW_fst, rotKKt_fst]
  rw [hrot]
  exact labelSim_capNodeW X NT Dd hpos transportLabel coreOf rail p hPS e0 addr (Dd.entOf p) (q0 := (e, b))
    (p' := (e, !b)) (by simp) h1

/-- **The nodes of the three runs read the labels of their keys.** -/
def LabelNodes (nodes : List (List (ℕ × Bool) × NodeC R)) : Prop :=
  ∀ n ∈ nodes, LabelSim X NT Dd hpos transportLabel coreOf rail p n.1 n.2.1 n.2.2.2

/-- **One step of the elimination keeps the reading of the labels.** -/
theorem labelNodes_elimStepC (hPS : PortSegLabels Dd p) (e0 : ℕ) (addr : ℕ → ℕ)
    {nodes : List (List (ℕ × Bool) × NodeC R)} (h : LabelNodes X NT Dd hpos transportLabel coreOf rail p nodes) :
    LabelNodes X NT Dd hpos transportLabel coreOf rail p (elimStepC NT Dd p (Dd.segsOf p) (Dd.entOf p) e0 addr nodes)
        := by
  unfold elimStepC
  rcases hf : fuseSplit nodes with _ | ⟨⟨e, b⟩, x, y, rest⟩
  · rcases hc : capSplit nodes with _ | ⟨⟨e, b⟩, x, rest⟩
    · exact h
    · obtain ⟨hperm, hex, hadj⟩ := capSplit_spec hc
      obtain ⟨rest', hrot⟩ := rotate_of_adjacentIn hex hadj
      have hmx : x ∈ nodes := hperm.symm.subset List.mem_cons_self
      intro n hn
      rcases List.mem_cons.mp hn with rfl | hn
      · exact labelSim_capLoopC X NT Dd hpos transportLabel coreOf rail p hPS e0 addr e b (by simpa using hrot)
          (h x hmx)
      · exact h n (hperm.symm.subset (List.mem_cons_of_mem _ hn))
  · obtain ⟨hperm, hex, hey⟩ := fuseSplit_spec hf
    have hmx : x ∈ nodes := hperm.symm.subset List.mem_cons_self
    have hmy : y ∈ nodes := hperm.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self)
    intro n hn
    rcases List.mem_cons.mp hn with rfl | hn
    · exact labelSim_fuseC X NT Dd hpos transportLabel coreOf rail p hPS e0 addr e b hex hey (h x hmx) (h y hmy)
    · exact h n (hperm.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hn)))

/-- **The elimination keeps the reading of the labels.** -/
theorem labelNodes_eliminateC (hPS : PortSegLabels Dd p) (e0 : ℕ) (addr : ℕ → ℕ) :
    ∀ (k : ℕ) (nodes : List (List (ℕ × Bool) × NodeC R)),
      LabelNodes X NT Dd hpos transportLabel coreOf rail p nodes →
      LabelNodes X NT Dd hpos transportLabel coreOf rail p (eliminateC NT Dd p (Dd.segsOf p) (Dd.entOf p) e0 addr k
          nodes)
  | 0, _, h => h
  | k + 1, _, h => labelNodes_eliminateC hPS e0 addr k _ (labelNodes_elimStepC X NT Dd hpos transportLabel coreOf rail p
      hPS e0 addr h)

/-- **The tensor product of the nodes at the end reads the labels of their keys.** -/
theorem labelSim_closeC (e0 : ℕ) : ∀ nodes : List (List (ℕ × Bool) × NodeC R),
    LabelNodes X NT Dd hpos transportLabel coreOf rail p nodes →
    LabelSim X NT Dd hpos transportLabel coreOf rail p (nodes.flatMap Prod.fst) (closeNodesW e0 (nodes.map projW))
      (closeNodesKt e0 (nodes.map projK))
  | [], _ => ⟨rfl, rfl, by simp, List.Forall₂.nil⟩
  | n :: rest, h => labelSim_tensorW X NT Dd hpos transportLabel coreOf rail p (h n List.mem_cons_self)
      (labelSim_closeC e0 rest fun m hm => h m (List.mem_cons_of_mem _ hm))

end Sim

/-! ## The labels read at the word nodes of an owner -/

section Turns

variable {L : ExactFieldPresentation} {R : RecordDatum L}
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (Dd : ReplayDeco)
  (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (rail : Letter → Bool)
  (p : MacroState) (v : MacroVertex) (mem : ℕ × Bool × Bool × ℕ → AccTerm) (cw cv : ℕ → List AccTerm)
  (val : (ℕ × ℕ) × Bool → AccTerm) (leaf' fr' : ℕ → R.Perms) (addrs : List ℕ) (trips : List (ℕ × ℕ × ℕ))

/-- **An oracle value reads the labels of its items**: one key, and the label of every end the items read is read by a
reference of the value. -/
def TurnLabel (t : ℕ × DecoSel R AccTerm) (it : ℕ × List (ReadItem R)) : Prop :=
  t.1 = it.1 ∧ ∀ e d g, ReadItem.letter e d g ∈ it.2 → RefLabel (Dd.prog p) t.2 (endLetter Dd p e).2.1

/-- **The segments of the words of a recipe carry the labels of their letters**: the decorated word of the segment `j`
of the word at `a` has a letter with the label of the letter `j` (at either end). -/
def WordLabels : Prop :=
  ∀ a ∈ addrs, ∀ j (h : j < (Dd.segsAt p (Dd.raOf p a)).length) (b : Bool),
    ∃ u ∈ decoWordAt (Dd.prog p) ((Dd.segsAt p (Dd.raOf p a))[j]).1 ((Dd.segsAt p (Dd.raOf p a))[j]).2.1,
      u.2.1 = (endLetter Dd p (.own (a, j) b)).2.1

variable {Dd p addrs} in
/-- **A segment list holding the segment `j` of a word reads the label of its letter `j`**, its members covering it. -/
theorem refLabel_word (hW : WordLabels Dd p addrs) {a : ℕ} (ha : a ∈ addrs) {G : Type}
    {l : List (ℕ × Bool × Bool × ℕ)} {ms : List G} (hl : l.length ≤ ms.length) {j : ℕ}
    (hj : j < (Dd.segsAt p (Dd.raOf p a)).length) (hs : (Dd.segsAt p (Dd.raOf p a))[j] ∈ l) (b : Bool) :
    RefLabel (R := R) (Dd.prog p) (segSel l ms) (endLetter Dd p (.own (a, j) b)).2.1 :=
  refLabel_segSel hl hs (hW a ha j hj b)

/-- The ends read by the letters of a word are its letters. -/
theorem mem_wordItems {a n : ℕ} {b d0 : Bool} {e : CEnd} {d : Bool} {g : AccTerm}
    (h : ReadItem.letter e d g ∈ (wordItems a n b d0 : List (ReadItem R))) : ∃ j < n, e = .own (a, j) b := by
  obtain ⟨j, hj, hjeq⟩ := List.mem_map.mp h
  simp only [ReadItem.letter.injEq] at hjeq
  exact ⟨j, List.mem_range.mp hj, hjeq.1.symm⟩

/-- **The oracle value of a table reads the labels of its items** (Lemma 14.37): a transport its first target segment,
a strip the segments of its far word, a leaf every target segment at its four slots; another table reads literal
letters only. -/
theorem turnsLabel_coupon (hW : WordLabels Dd p addrs)
    (hT : TableVals NT Dd transportLabel coreOf p mem leaf' fr' trips) {l s t offW offV : ℕ} {ms : List AccTerm}
    (hC : CreatorsAt NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) mem cw cv (.coupon l s t) offW offV)
    (ha : ∀ a ∈ (Expr.coupon l s t).addresses, a ∈ addrs) (hc : (l, s, t) ∈ trips) :
    List.Forall₂ (TurnLabel Dd p)
      (passTurns NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) cw cv
        (routeTabVOf hpos X Dd.progOf Dd.addrOf Dd.segsAt transportLabel coreOf (stripLetterVal Dd.segsAt) p v) rail
        (.coupon l s t) offW offV ms)
      (passReads X NT Dd hpos transportLabel coreOf rail p (.coupon l s t) offW) := by
  simp only [passTurns, passReads]
  by_cases hL : NT.listOne l = true
  swap
  · simp only [hL, Bool.false_eq_true, ↓reduceIte]
    exact .nil
  simp only [hL, ↓reduceIte]
  have hta : t ∈ addrs := ha t (by simp [Expr.addresses])
  have hcw : cw (offW + inWords NT (Dd.words p) l (Dd.raOf p s) (Dd.raOf p t)) =
      (Dd.segsAt p (Dd.raOf p t)).map mem := by
    have hn := one_le_wordCount_tableExpr (NT := NT) (ws := Dd.words p) (l := l) (s := Dd.raOf p s)
      (t := Dd.raOf p t)
    have hw : wordCount (recipeC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (.coupon l s t)) =
        inWords NT (Dd.words p) l (Dd.raOf p s) (Dd.raOf p t) +
          wordCount (tableExpr NT (Dd.words p) l (Dd.raOf p s) (Dd.raOf p t)) :=
      wordCount_couponExpr_listOne hL
    have e := hC.1 (offW + inWords NT (Dd.words p) l (Dd.raOf p s) (Dd.raOf p t)) (by omega) (by omega)
    simpa [cwAt, hL] using e
  by_cases htl : l = transportLabel
  · rw [routeTabVOf_transport hpos X Dd.progOf Dd.addrOf Dd.segsAt transportLabel coreOf _ p v htl]
    simp only [htl, ↓reduceIte, Option.map_some, Option.toList_some]
    obtain ⟨ν, rest, hνr⟩ : ∃ ν rest, Dd.segsAt p (Dd.raOf p t) = ν :: rest := by
      cases h : Dd.segsAt p (Dd.raOf p t) with
      | nil => exact absurd h (hT.transports _ hc hL htl)
      | cons ν rest => exact ⟨ν, rest, rfl⟩
    refine .cons ⟨rfl, fun e d g he => ?_⟩ .nil
    simp only [List.mem_singleton, ReadItem.letter.injEq] at he
    obtain ⟨rfl, -, -⟩ := he
    have h0 : 0 < (Dd.segsAt p (Dd.raOf p t)).length := by rw [hνr]; simp
    refine refLabel_word hW hta (by simp) h0 ?_ true
    have e : (Dd.segsAt p (Dd.raOf p t))[0] = (Dd.segsAt p (Dd.raOf p t)).headD (0, false, false, 0) := by
      simp only [hνr, List.getElem_cons_zero, List.headD_cons]
    rw [e]
    exact List.mem_singleton_self _
  · simp only [htl, ↓reduceIte]
    rcases hk : coreOf l with _ | k
    · -- a table read by its literal readers
      simp only [routeTabVOf, htl, ↓reduceIte, hk]
      cases X.table l (portWordAt (compressWords Dd.progOf Dd.addrOf p) (Dd.raOf p s, false))
          (portWordAt (compressWords Dd.progOf Dd.addrOf p) (Dd.raOf p t, false)) with
      | none => exact .nil
      | some e =>
          refine .cons ⟨rfl, fun e' d g he => ?_⟩ .nil
          simp at he
    · cases k with
      | sl b =>
          -- a strip reads the segments of its far word
          obtain ⟨hlen2, -⟩ := hT.strips _ hc hL htl ⟨b, hk⟩
          dsimp only at hlen2
          simp only [routeTabVOf, htl, ↓reduceIte, hk, stripLetterVal, Option.map_some, Option.toList_some]
          refine .cons ⟨rfl, fun e d g he => ?_⟩ .nil
          have he' : ∃ j < ((Dd.segsAt p (Dd.raOf p t)).length - (Dd.segsAt p (Dd.raOf p s)).length) / 2,
              e = .own (t, j) true := by
            rcases List.mem_append.mp he with he | he
            · exact mem_wordItems he
            · exact mem_wordItems (List.mem_reverse.mp he)
          obtain ⟨j, hj, rfl⟩ := he'
          have hjt : j < (Dd.segsAt p (Dd.raOf p t)).length := by omega
          refine refLabel_cat_left (refLabel_word hW hta ?_ hjt ?_ true)
          · rw [hcw]
            simp
          · have hjk : j < ((Dd.segsAt p (Dd.raOf p t)).take
                (((Dd.segsAt p (Dd.raOf p t)).length - (Dd.segsAt p (Dd.raOf p s)).length) / 2)).length := by
              simp only [List.length_take]
              omega
            have hm := List.getElem_mem hjk
            rwa [List.getElem_take] at hm
      | dl b =>
          -- a leaf reads every target segment at its four slots
          simp only [routeTabVOf, htl, ↓reduceIte, hk, Option.map_some, Option.toList_some]
          refine .cons ⟨rfl, fun e d g he => ?_⟩ .nil
          obtain ⟨j, hj, hjm⟩ := List.mem_flatMap.mp he
          have hj' : j < (Dd.segsAt p (Dd.raOf p t)).length := List.mem_range.mp hj
          have hje : e = .own (t, j) true := by
            simp only [List.mem_cons, ReadItem.letter.injEq, List.not_mem_nil, or_false] at hjm
            rcases hjm with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> exact h
          subst hje
          unfold leafTableVal
          refine refLabel_word hW hta ?_ hj' ?_ true
          · rw [length_leafSegs, hcw, length_leafMems, List.length_map]
          · unfold leafSegs
            exact List.mem_flatMap.mpr ⟨_, List.getElem_mem hj', by simp⟩
      | cl b ch =>
          simp only [routeTabVOf, htl, ↓reduceIte, hk]
          cases X.table l (portWordAt (compressWords Dd.progOf Dd.addrOf p) (Dd.raOf p s, false))
              (portWordAt (compressWords Dd.progOf Dd.addrOf p) (Dd.raOf p t, false)) with
          | none => exact .nil
          | some e =>
              refine .cons ⟨rfl, fun e' d g he => ?_⟩ .nil
              simp at he
      | cu b =>
          simp only [routeTabVOf, htl, ↓reduceIte, hk]
          cases X.table l (portWordAt (compressWords Dd.progOf Dd.addrOf p) (Dd.raOf p s, false))
              (portWordAt (compressWords Dd.progOf Dd.addrOf p) (Dd.raOf p t, false)) with
          | none => exact .nil
          | some e =>
              refine .cons ⟨rfl, fun e' d g he => ?_⟩ .nil
              simp at he
      | dp b =>
          simp only [routeTabVOf, htl, ↓reduceIte, hk]
          cases X.table l (portWordAt (compressWords Dd.progOf Dd.addrOf p) (Dd.raOf p s, false))
              (portWordAt (compressWords Dd.progOf Dd.addrOf p) (Dd.raOf p t, false)) with
          | none => exact .nil
          | some e =>
              refine .cons ⟨rfl, fun e' d g he => ?_⟩ .nil
              simp at he

/-- **The oracle values of a recipe read the labels of the items of their word nodes** (Lemma 14.37), key by
key: a read cup the segments of its word under the members of its creator, a read cap off the rails the segments of
its word under the members arriving on its word half, the tables as in `turnsLabel_coupon`; the members cover the
segments by the lengths of the creators and of the members arriving at the arms (`FlowIn`). -/
theorem turnsLabel (hW : WordLabels Dd p addrs)
    (hT : TableVals NT Dd transportLabel coreOf p mem leaf' fr' trips) :
    ∀ (r : SymPlGH.Record.Direct.Expr) (offW offV : ℕ) (ms : List AccTerm), r.Typed p.1.1 →
      (∀ a ∈ r.addresses, (Dd.segsAt p (Dd.raOf p a)).length = (p.1.1.word a).length) →
      CreatorsAt NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) mem cw cv r offW offV →
      FlowLaws NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) mem p.1.1 val r offV →
      FlowIn NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) p.1.1 val r offV ms →
      (∀ a ∈ r.addresses, a ∈ addrs) → (∀ c ∈ recipeTriples r, c ∈ trips) →
      List.Forall₂ (TurnLabel Dd p)
        (passTurns NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) cw cv
          (routeTabVOf hpos X Dd.progOf Dd.addrOf Dd.segsAt transportLabel coreOf (stripLetterVal Dd.segsAt) p v) rail
          r offW offV ms)
        (passReads X NT Dd hpos transportLabel coreOf rail p r offW)
  | .coupon l s t, _, _, _, _, _, hC, _, _, ha, hc =>
      turnsLabel_coupon X NT Dd hpos transportLabel coreOf rail p v mem cw cv leaf' fr' addrs trips hW hT hC ha
        (hc _ (by simp [recipeTriples]))
  | .identity _, _, _, _, _, _, _, _, _, _, _ => by simp only [passTurns, passReads]; exact .nil
  | .cup a, offW, offV, ms, _, hlen, hC, _, _, ha, _ => by
      have haa : a ∈ addrs := ha a (by simp [Expr.addresses])
      have hcw : cw offW = (Dd.segsAt p (Dd.raOf p a)).map mem := by
        have e := hC.1 offW le_rfl (by simp [recipeC, translateRecipeCut, wordCount])
        simpa [cwAt] using e
      simp only [passTurns, passReads]
      refine .cons ⟨rfl, fun e d g he => ?_⟩ .nil
      have he' : ∃ j < (Dd.segsAt p (Dd.raOf p a)).length, ∃ b, e = .own (a, j) b := by
        rcases List.mem_append.mp he with he | he
        · obtain ⟨j, hj, rfl⟩ := mem_wordItems he
          exact ⟨j, hj, true, rfl⟩
        · obtain ⟨j, hj, rfl⟩ := mem_wordItems (List.mem_reverse.mp he)
          exact ⟨j, hj, false, rfl⟩
      obtain ⟨j, hj, b, rfl⟩ := he'
      refine refLabel_word hW haa ?_ hj (List.mem_append_left _ (List.getElem_mem hj)) b
      rw [hcw]
      simp [dualSegs]
  | .cap a, offW, offV, ms, _, hlen, _, _, hin, ha, _ => by
      have haa : a ∈ addrs := ha a (by simp [Expr.addresses])
      have hn : (Dd.segsAt p (Dd.raOf p a)).length = (p.1.1.word a).length := hlen a (by simp [Expr.addresses])
      simp only [passTurns, passReads]
      by_cases hrw : railWord rail (portWordAt (Dd.words p) (Dd.raOf p a, false)) = true
      · simp only [hrw, ↓reduceIte]
        exact .nil
      simp only [hrw, Bool.false_eq_true, ↓reduceIte]
      refine .cons ⟨rfl, fun e d g he => ?_⟩ .nil
      have hml' : ms.length = 2 * (Dd.segsAt p (Dd.raOf p a)).length := by
        have hml := hin.1
        simp [Expr.srcPos, Expr.length_posWord] at hml
        omega
      have he' : ∃ j < (Dd.segsAt p (Dd.raOf p a)).length, ∃ b, e = .own (a, j) b := by
        rcases List.mem_append.mp he with he | he
        · obtain ⟨j, hj, rfl⟩ := mem_wordItems (List.mem_reverse.mp he)
          exact ⟨j, hj, true, rfl⟩
        · obtain ⟨j, hj, rfl⟩ := mem_wordItems he
          exact ⟨j, hj, false, rfl⟩
      obtain ⟨j, hj, b, rfl⟩ := he'
      refine refLabel_word hW haa ?_ hj (List.mem_append_right _ (List.getElem_mem hj)) b
      simp only [List.length_append, dualSegs, List.length_reverse, List.length_map]
      omega
  | .comp f g, offW, offV, ms, hTy, hlen, hC, hF, hin, ha, hc => by
      obtain ⟨hinf, hing⟩ := flowIn_comp NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) mem cw cv p.1.1 val
        hTy hlen hC hF hin
      obtain ⟨hTf, hTg, -⟩ := hTy
      obtain ⟨hFf, hFg, -⟩ := hF
      obtain ⟨hCf, hCg⟩ := creatorsAt_comp hC
      simp only [passTurns, passReads]
      exact List.rel_append
        (turnsLabel hW hT f offW offV ms hTf (fun a h => hlen a (List.mem_append_left _ h)) hCf hFf hinf
          (fun a h => ha a (List.mem_append_left _ h)) (fun c h => hc c (List.mem_append_left _ h)))
        (turnsLabel hW hT g _ _ _ hTg (fun a h => hlen a (List.mem_append_right _ h)) hCg hFg hing
          (fun a h => ha a (List.mem_append_right _ h)) (fun c h => hc c (List.mem_append_right _ h)))
  | .tensor f g, offW, offV, ms, hTy, hlen, hC, hF, hin, ha, hc => by
      obtain ⟨hinf, hing⟩ := flowIn_tensor NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) p.1.1 val
        hlen hin
      obtain ⟨hTf, hTg⟩ := hTy
      obtain ⟨hFf, hFg⟩ := hF
      obtain ⟨hCf, hCg⟩ := creatorsAt_tensor hC
      simp only [passTurns, passReads]
      exact List.rel_append
        (turnsLabel hW hT f offW offV _ hTf (fun a h => hlen a (List.mem_append_left _ h)) hCf hFf hinf
          (fun a h => ha a (List.mem_append_left _ h)) (fun c h => hc c (List.mem_append_left _ h)))
        (turnsLabel hW hT g _ _ _ hTg (fun a h => hlen a (List.mem_append_right _ h)) hCg hFg hing
          (fun a h => ha a (List.mem_append_right _ h)) (fun c h => hc c (List.mem_append_right _ h)))

variable {Dd p} in
/-- **An oracle value reads the labels of the items of its key**, the keys distinct. -/
theorem label_of_forall₂ {A : List (ℕ × DecoSel R AccTerm)} {B : List (ℕ × List (ReadItem R))}
    (h : List.Forall₂ (TurnLabel Dd p) A B) (hnd : (A.map Prod.fst).Nodup) :
    ∀ t ∈ A, ∀ e d g, ReadItem.letter e d g ∈ (B.lookup t.1).getD [] →
      RefLabel (Dd.prog p) t.2 (endLetter Dd p e).2.1 := by
  intro t ht
  obtain ⟨b, hb, hk, hD⟩ := exists_of_forall₂ h t ht
  have hkeys : A.map Prod.fst = B.map Prod.fst := map_eq_of_forall₂ _ _ (fun _ _ hab => hab.1) h
  have hndB : (B.map Prod.fst).Nodup := hkeys ▸ hnd
  have hb' : (t.1, b.2) ∈ B := by rw [hk]; exact hb
  rw [lookup_of_mem_nodup hndB hb', Option.getD_some]
  exact hD

end Turns

/-! ## The labels at a terminal state -/

section Terminal

variable {L : ExactFieldPresentation} {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K)
  (carries : Fin R.signature.coupons → Bool) (tableSrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (stripL : ℕ → Bool)
  (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (chartL listOne : ℕ → Bool)
  (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (rail : Letter → Bool) (p : MacroState)

include T hpos in
/-- **The ports of a terminal state read the labels of their exposed ends** (Lemma 14.34): the values read off the
starting nodes carry the starts of the program at the ends (`wOf`). -/
theorem portSegLabels_terminal
    (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p) :
    PortSegLabels (termDeco NT listOne tsrc rail p) p :=
  portSegLabels_of_portLetters _ p (portLetters_wOf X NT T carries tableSrc stripL hpos transportLabel coreOf chartL
    listOne tsrc rail p (fun _ => (1 : R.Perms)) (fun _ _ _ => (1 : R.Perms)) hB) fun _ => rfl

/-- **The starting node of a vertex of a terminal state reads the labels of its keys** (Lemma 14.34): one member per
segment at every port, one letter per segment, and at an owner the oracle values of its recipe read the labels of the
items of their word nodes (`turnsLabel`); a coupon node has no key. -/
theorem labelSim_vertex
    (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p) {i : ℕ}
    (hi : i < p.1.2.2.length) :
    LabelSim X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p
      (nodeAt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p i).1
      (nodeAt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p i).2.1
      (nodeAt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p i).2.2.2 := by
  set Dd := termDeco NT listOne tsrc rail p with hDd
  have hF := hB.segs
  have hvm := vertexAt_mem p hi
  have hlen : ∀ q ∈ (vertexAt p i).2, (Dd.portSegs p q).length = portLen p q :=
    fun q hq => length_portSegs_terminal' hF (hF.wf.ports _ hvm q hq)
  have hl := lens_portsDeco NT Dd p (vertexAt p i)
  have hlenP : (nodePortsDeco Dd.addrOf Dd.segsAt Dd.memOf (Dd.resetFlags NT) p (vertexAt p i)).length =
      (vertexAt p i).2.length := hl.length_eq.symm
  refine ⟨rfl, by simp [nodeAt, wNodeOf, hlenP], ?_, ?_⟩
  · intro m hm
    have hm' : m < (vertexAt p i).2.length := hm
    simp only [nodeAt, wNodeOf]
    rw [getD_map_map, List.length_map, forall₂_getD_length (0, false) hl m hm']
    exact hlen _ (by rw [List.getD_eq_getElem _ _ hm']; exact List.getElem_mem hm')
  · simp only [nodeAt, wNodeOf, kNodeOf]
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    refine List.forall₂_same.mpr fun t ht => ⟨rfl, fun e d g he => ?_⟩
    rw [refLabel_map]
    rcases hv : (vertexAt p i).1 with l | r
    · simp [decoTurnsOf, nodeTurnsOf, hv] at ht
    · simp only [originRead, hv] at he
      set mem := Dd.memOf p (vertexAt p i) with hmem
      set cw := cwDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p (vertexAt p i) with hcw
      set cv := cvDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p (vertexAt p i) with hcv
      set val := ownerVal listOne tsrc rail NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) p
        (anchorValue listOne tsrc rail NT p (vertexAt p i) r) (vertexAt p i) r with hval
      have hTy : r.Typed p.1.1 := (hF.words _ hvm r hv).1
      have hlenr : ∀ a ∈ r.addresses, (Dd.segsAt p (Dd.raOf p a)).length = (p.1.1.word a).length :=
        fun a ha => segsLen_terminal hF hvm hv ha
      have hCr : CreatorsAt NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) mem cw cv r 0 0 := by
        have e1 : cw = cwAt NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) mem r 0 := by
          simp only [hcw, cwDecoOf, hv]
          rfl
        have e2 : cv = cvAt NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) mem r 0 := by
          simp only [hcv, cvDecoOf, hv]
          rfl
        rw [e1, e2]
        exact creatorsAt_self _ _ _ _ _ _ r
      have hFl := flowLaws_terminal (rail := rail) hF X carries hB.coupons hvm hv (hB.once _ hvm r hv)
      have hsrc0 : r.srcPos p.1.1 = [] := by
        obtain ⟨hLT, hSrc, -⟩ := ownerLab_spec hF hvm hv
        have h := congrArg List.length hSrc
        rw [Expr.lblSrc_eq p.1.1 listOne tsrc _ r hLT] at h
        simp only [List.length_map, List.length_nil] at h
        exact List.eq_nil_of_length_eq_zero h
      have hin : FlowIn NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) p.1.1 val r 0 [] :=
        ⟨by simp [hsrc0], fun j hj => by simp [hsrc0] at hj⟩
      have hW := wordVals_terminal X NT T carries tableSrc stripL hpos transportLabel coreOf chartL listOne tsrc rail p
        (fun _ => (1 : R.Perms)) (fun _ _ _ => (1 : R.Perms)) hB hi hv
      have hWL : WordLabels Dd p r.addresses := fun a ha j hj b => by
        rw [hW.letters a ha j hj b]
        exact ⟨_, List.mem_singleton_self _, rfl⟩
      have hT := tableVals_terminal X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p hB hi
        hv (fun _ => (1 : R.Perms)) (fun _ => (1 : R.Perms))
      have hA := turnsLabel X NT Dd hpos transportLabel coreOf rail p (vertexAt p i) mem cw cv val
        (fun _ => (1 : R.Perms)) (fun _ => (1 : R.Perms)) r.addresses (recipeTriples r) hWL hT r 0 0 [] hTy hlenr hCr
        hFl hin (fun _ h => h) (fun _ h => h)
      have hkeys := passTurns_nodup NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) cw cv
        (routeTabVOf hpos X Dd.progOf Dd.addrOf Dd.segsAt transportLabel coreOf (stripLetterVal Dd.segsAt) p
          (vertexAt p i)) rail r 0 0 []
      have ht' : t ∈ passTurns NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) cw cv
          (routeTabVOf hpos X Dd.progOf Dd.addrOf Dd.segsAt transportLabel coreOf (stripLetterVal Dd.segsAt) p
            (vertexAt p i)) rail r 0 0 [] := by
        simpa [decoTurnsOf, nodeTurnsOf, hv] using ht
      exact label_of_forall₂ hA hkeys t ht' e d g he

/-- **The starting nodes of a terminal state read the labels of their keys.** -/
theorem labelNodes_initC
    (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p) :
    LabelNodes X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p
      (initC X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p) := by
  intro n hn
  obtain ⟨i, hi, rfl⟩ := mem_initC X NT T _ hpos transportLabel coreOf rail p hn
  exact labelSim_vertex X NT T carries tableSrc stripL hpos transportLabel coreOf chartL listOne tsrc rail p hB hi

/-- **The final node of the oracle of a terminal state reads the labels of its keys** (Lemma 14.34): the starting nodes
read them, and the elimination and its closure keep the reading. -/
theorem labelSim_final
    (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p) :
    LabelSim X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p
      ((runC X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).flatMap Prod.fst)
      (decoFinalW X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p)
      (finalKt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p) := by
  rw [decoFinalW_eq, finalKt_eq]
  exact labelSim_closeC X NT _ hpos transportLabel coreOf rail p _ _
    (labelNodes_eliminateC X NT _ hpos transportLabel coreOf rail p
      (portSegLabels_terminal X NT T carries tableSrc stripL hpos transportLabel coreOf chartL listOne tsrc rail p hB)
      _ _ _ _
      (labelNodes_initC X NT T carries tableSrc stripL hpos transportLabel coreOf chartL listOne tsrc rail p hB))

/-- **At every key of the oracle of a terminal state the labels its origin reads are read by its value** (Lemma 14.34):
the key is a key of the tracking elimination, and the label of every end its origin reads is carried by a letter of a
reference of the value. -/
theorem refLabel_decoFinalW_keys
    (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p) {off : ℕ}
    {σ : DecoSel R AccTerm}
    (hσ : (decoFinalW X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).2.2.1.lookup off =
      some σ) :
    ∃ o, (finalKt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).2.2.1.lookup off =
        some o ∧ ∀ e d g, ReadItem.letter e d g ∈ originRead X NT (termDeco NT listOne tsrc rail p) hpos transportLabel
          coreOf rail p o →
        RefLabel ((termDeco NT listOne tsrc rail p).prog p) σ
          (endLetter (termDeco NT listOne tsrc rail p) p e).2.1 := by
  obtain ⟨o, ho, -, hD⟩ := lookup_rel (fun a b hab => hab.1)
    (labelSim_final X NT T carries tableSrc stripL hpos transportLabel coreOf chartL listOne tsrc rail p hB).turns
    off σ hσ
  exact ⟨o, ho, hD⟩

/-- **The labels read at a key are read by its value**, at the origin of the key in the tracking elimination. -/
theorem refLabel_decoFinalW_ends
    (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p) {off : ℕ}
    {σ : DecoSel R AccTerm} {o : KeyOrigin}
    (hσ : (decoFinalW X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).2.2.1.lookup off =
      some σ)
    (ho : (finalKt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).2.2.1.lookup off =
      some o) :
    ∀ e d g, ReadItem.letter e d g ∈ originRead X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail
        p o →
      RefLabel ((termDeco NT listOne tsrc rail p).prog p) σ (endLetter (termDeco NT listOne tsrc rail p) p e).2.1 := by
  obtain ⟨o', ho', hD⟩ := refLabel_decoFinalW_keys X NT T carries tableSrc stripL hpos transportLabel coreOf chartL
    listOne tsrc rail p hB hσ
  obtain rfl : o = o' := Option.some.inj (ho.symm.trans ho')
  exact hD

end Terminal

end CutGraph

end SymPlGH.Record.Direct
