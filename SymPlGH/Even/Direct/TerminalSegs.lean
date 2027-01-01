module

public import SymPlGH.Even.Direct.TerminalFlip
public import SymPlGH.Even.Direct.Replay.ReplayPortLabels
public import SymPlGH.Even.Direct.StartsDistinct

/-!
# The segments of the owner recipes at a terminal state

Lemma 14.34 (the access to the word program: an owner recipe has empty source and
target equal to the concatenation of its ordered port words; each segment references a ribbon interval forward or in
reversed dual order, or starts a fresh letter) and Lemma 14.35 (typing an owner compares the address, the orientation
and the direction).

At a state whose owners read their own addresses, every letter of an owner recipe lies on one strand of the recipe
(`Expr.Linked`). A strand meeting a port references the letter node of the first port it meets, in the orientation and
direction of its label; a strand meeting no port references the copy of its first letter in the written recipe words,
and its letters carry the fresh label of that copy (`letterKey`, `terminalSegs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-! ## The datum -/

/-- The word addresses read by the recipe of a node (none at a coupon). -/
def ownerAddrs (v : MacroVertex) : List ℕ :=
  match v.1 with
  | .inl _ => []
  | .inr recipe => recipe.addresses

/-- The word addresses read by the owner recipes of a list of nodes. -/
def recipeAddrsOf (vs : List MacroVertex) : List ℕ := vs.flatMap ownerAddrs

open Classical in
/-- **The labelling of an owner** (for Lemma 9.14): a labelling of the addresses of its recipe typing it from the
empty word to the labels of its ports, when there is one, under which every strand meeting no port starts at its
chosen end (`Expr.OutStarts`: at the end inside a coupon of an output letter, whose start carries a variable, when only
one of its two ends without a partner is such an end, else at the earlier of the two; a strand without such ends
leaves its first letter at its second end), when the recipe reads each address once, is typed and its tables continue
every letter once and continue their letters. Its directions are then unique (`ownerLab_dir_eq`). -/
def ownerLab (p : MacroState) (v : MacroVertex) : ℕ → List LabelSeg :=
  match v.1 with
  | .inl _ => fun _ => []
  | .inr r => Classical.epsilon fun lab => r.LabelTyped lab p.1.1 listOne tsrc ∧ r.lblSrc lab = [] ∧
      r.lblTgt lab = v.2.flatMap (portLabels p) ∧
      (r.addresses.Nodup → r.TablesOnce p.1.1 listOne tsrc → r.Typed p.1.1 →
        Expr.TablesContinue p.1.1 listOne tsrc r → Expr.OutStarts p.1.1 listOne tsrc lab r)

/-- The owner reading an address. -/
def addrOwner (p : MacroState) (a : ℕ) : Option MacroVertex := p.1.2.2.find? fun v => (ownerAddrs v).contains a

open Classical in
/-- The first place of the target of a recipe on the strand of a letter, when the strand meets one. -/
def portIndex (ws : WordProgram) (r : SymPlGH.Record.Direct.Expr) (x : ℕ × ℕ) : Option ℕ :=
  (List.range (r.tgtPos ws).length).find? fun k =>
    decide (∃ y b, (r.tgtPos ws)[k]? = some (y, b) ∧ r.Linked ws listOne tsrc x y)

open Classical in
/-- The first letter of a recipe on the strand of a letter. -/
def strandRep (ws : WordProgram) (r : SymPlGH.Record.Direct.Expr) (x : ℕ × ℕ) : ℕ × ℕ :=
  ((r.addresses.flatMap (Expr.posWord ws)).find? fun y => decide (r.Linked ws listOne tsrc x y)).getD x

/-- **The key of a letter of an owner recipe** (for Lemma 9.14): on a strand meeting a port, the
letter node of the first
port it meets, with the orientation and direction of its label; on a strand meeting no port, the copy of the first
letter of the strand in the written recipe words, read in the orientation of the letter against that first letter. -/
def letterKey (p : MacroState) (v : MacroVertex) (r : SymPlGH.Record.Direct.Expr) (x : ℕ × ℕ) : ℕ × Bool × Bool :=
  match portIndex listOne tsrc p.1.1 r x with
  | some k => (((portSegsZero p v).getD k (0, false, false, 0)).1, (Expr.labOf (ownerLab listOne tsrc p v) x).2.1,
      (Expr.labOf (ownerLab listOne tsrc p v) x).2.2)
  | none =>
      let y := strandRep listOne tsrc p.1.1 r x
      let c := (chainOccs p y.1).getD y.2 (0, false)
      (c.1, if (Expr.labOf (ownerLab listOne tsrc p v) x).2.1 = (Expr.labOf (ownerLab listOne tsrc p v) y).2.1 then c.2
        else !c.2, (Expr.labOf (ownerLab listOne tsrc p v) x).2.2)

/-- **The segments of the recipe words at a terminal state** (for Lemma 9.14): the keys of their letters, with the
ranks `rk`. -/
def terminalSegs (rk : ℕ → ℕ → ℕ) (p : MacroState) (a : ℕ) : List (ℕ × Bool × Bool × ℕ) :=
  match addrOwner p a with
  | some v =>
      match v.1 with
      | .inr r => (Expr.posWord p.1.1 a).map fun x =>
          ((letterKey listOne tsrc p v r x).1, (letterKey listOne tsrc p v r x).2.1,
            (letterKey listOne tsrc p v r x).2.2, rk x.1 x.2)
      | .inl _ => []
  | none => []

/-! ## The segments of the source and the target of a recipe -/

/-- A segment read dualized. -/
def dualSeg (s : ℕ × Bool × Bool × ℕ) : ℕ × Bool × Bool × ℕ := (s.1, !s.2.1, !s.2.2.1, s.2.2.2)

section SegsOfLetters

variable (ws : WordProgram) (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (ra : ℕ → ℕ) (σ : ℕ × ℕ → ℕ × Bool × Bool × ℕ)

/-- **The source segments of a recipe are the segments of its letters**, dualized where the source reads a letter
dualized, when the segments at every address of the recipe are those of its letters. -/
theorem segSrc_eq_map : ∀ r : SymPlGH.Record.Direct.Expr,
    (∀ a ∈ r.addresses, segs (ra a) = (Expr.posWord ws a).map σ) →
    r.segSrc segs ra = (r.srcPos ws).map fun xb => if xb.2 then dualSeg (σ xb.1) else σ xb.1
  | .coupon _ s _, h => by
      simp [Expr.segSrc, Expr.srcPos, h s (by simp [Expr.addresses]), List.map_map, Function.comp_def]
  | .identity w, h => by
      simp [Expr.segSrc, Expr.srcPos, h w (by simp [Expr.addresses]), List.map_map, Function.comp_def]
  | .cup _, _ => rfl
  | .cap w, h => by
      simp [Expr.segSrc, Expr.srcPos, h w (by simp [Expr.addresses]), dualSegs, dualSeg, List.map_map,
        Function.comp_def, List.map_reverse]
  | .comp f _, h => segSrc_eq_map f fun a ha => h a (List.mem_append_left _ ha)
  | .tensor f g, h => by
      simp only [Expr.segSrc, Expr.srcPos, List.map_append]
      rw [segSrc_eq_map f fun a ha => h a (List.mem_append_left _ ha),
        segSrc_eq_map g fun a ha => h a (List.mem_append_right _ ha)]

/-- **The target segments of a recipe are the segments of its letters**, dualized where the target reads a letter
dualized, when the segments at every address of the recipe are those of its letters. -/
theorem segTgt_eq_map : ∀ r : SymPlGH.Record.Direct.Expr,
    (∀ a ∈ r.addresses, segs (ra a) = (Expr.posWord ws a).map σ) →
    r.segTgt segs ra = (r.tgtPos ws).map fun xb => if xb.2 then dualSeg (σ xb.1) else σ xb.1
  | .coupon _ _ t, h => by
      simp [Expr.segTgt, Expr.tgtPos, h t (by simp [Expr.addresses]), List.map_map, Function.comp_def]
  | .identity w, h => by
      simp [Expr.segTgt, Expr.tgtPos, h w (by simp [Expr.addresses]), List.map_map, Function.comp_def]
  | .cup w, h => by
      simp [Expr.segTgt, Expr.tgtPos, h w (by simp [Expr.addresses]), dualSegs, dualSeg, List.map_map,
        Function.comp_def, List.map_reverse]
  | .cap _, _ => rfl
  | .comp _ g, h => segTgt_eq_map g fun a ha => h a (List.mem_append_right _ ha)
  | .tensor f g, h => by
      simp only [Expr.segTgt, Expr.tgtPos, List.map_append]
      rw [segTgt_eq_map f fun a ha => h a (List.mem_append_left _ ha),
        segTgt_eq_map g fun a ha => h a (List.mem_append_right _ ha)]

end SegsOfLetters

/-! ## The facts of the state the segments read -/

/-- **The facts of a state the segments of its owners read** (Lemmas 14.23 and 14.34): its owners read their own
addresses,
each owner recipe is typed by the labels of its ports and on the words at its ports, its tables continue their letters,
the drawing is well formed, and the replay of its starts reproduces its ribbons. -/
structure SegFacts (p : MacroState) : Prop where
  nodup : (recipeAddrsOf p.1.2.2).Nodup
  labels : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → ∃ lab : ℕ → List LabelSeg,
    r.LabelTyped lab p.1.1 listOne tsrc ∧ r.lblSrc lab = [] ∧ r.lblTgt lab = v.2.flatMap (portLabels p)
  words : p.1.OwnersTyped
  tables : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → Expr.TablesContinue p.1.1 listOne tsrc r
  wf : p.1.WellFormed
  history : p.StartsHistory

section Coupons

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} (X : CompressedExpansion R.signature)
  (NT : NodeTables R.signature) (carries : Fin R.signature.coupons → Bool) (transportLabel : ℕ)
  (coreOf : ℕ → Option CoreKind) (chartL : ℕ → Bool)

/-- **The coupons of the owner recipes of a state** (Lemma 14.34): the tables of list `1` are those of
the node tables, with the fresh outputs and the read inputs of the route; every occurrence is a coupon of the record
reading the letters of its words and carrying no position; a table whose first output starts a strand writes a
nonempty target beginning with a piece of one letter; a transport reads a source ending with a piece of one letter
(Lemma 14.24). -/
structure CouponFacts (p : MacroState) : Prop where
  listOneEq : NT.listOne = listOne
  fresh : NT.freshFlags = routeFreshFlags transportLabel coreOf chartL
  inFlagsEq : NT.inFlags = routeInFlags transportLabel
  occ : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → ∀ c ∈ recipeTriples r, listOne c.1 = false →
    ∃ k, NT.occOf c.1 (p.1.1.word c.2.1) (p.1.1.word c.2.2) = some k ∧
      R.signature.input k = (p.1.1.word c.2.1).map X.letterOf ∧
      R.signature.output k = (p.1.1.word c.2.2).map X.letterOf ∧ carries k = false
  heads : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → ∀ c ∈ recipeTriples r, listOne c.1 = true →
    headFresh transportLabel coreOf chartL c.1 = true → p.1.1.word c.2.2 ≠ [] ∧
      ∃ c' rest, spinePieces p.1.1 c.2.2 = c' :: rest ∧ (p.1.1.word c').length = 1
  lasts : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → ∀ c ∈ recipeTriples r, c.1 = transportLabel →
    ∃ init c', spinePieces p.1.1 c.2.1 = init ++ [c'] ∧ (p.1.1.word c').length = 1

end Coupons

/-- **A copy keeps a last piece of one letter** (Lemma 14.23): the spines of nodes of one shape are
of one shape piece by
piece, and a copied node with a nonempty spine lies in the second program. -/
theorem lastPiece_copyRel {ws ws' : WordProgram} {a b : ℕ} (h : CopyRel ws ws' a b) (ha : a < ws.length)
    {init : List ℕ} {c : ℕ} (hsp : spinePieces ws a = init ++ [c]) (hc : (ws.word c).length = 1) :
    ∃ init' c', spinePieces ws' b = init' ++ [c'] ∧ (ws'.word c').length = 1 := by
  have hne : ws.getD a .empty ≠ .empty := by
    intro h0
    obtain ⟨f, hf⟩ : ∃ f, ws.length = f + 1 := ⟨ws.length - 1, by omega⟩
    unfold spinePieces at hsp
    rw [hf] at hsp
    simp only [catSpine, h0] at hsp
    simp at hsp
  have hne' : ws'.getD b .empty ≠ .empty := by
    cases h with
    | empty ha' _ => exact absurd ha' hne
    | letter _ hb => rw [hb]; exact fun h => by cases h
    | cat _ hb _ _ _ _ => rw [hb]; exact fun h => by cases h
    | dual _ hb _ _ => rw [hb]; exact fun h => by cases h
  have hcopy := spinePieces_copyRel h ha (lt_length_of_getD_ne_empty hne')
  rw [hsp, ← List.forall₂_reverse_iff, List.reverse_append, List.reverse_singleton, List.singleton_append] at hcopy
  obtain ⟨c', rest, hc', -, hrev⟩ := List.forall₂_cons_left_iff.mp hcopy
  refine ⟨rest.reverse, c', ?_, by rw [hc'.word]; exact hc⟩
  rw [← List.reverse_reverse (spinePieces ws' b), hrev, List.reverse_cons]

variable {listOne tsrc}

/-! ## The ports read the drawing -/

/-- **The letters of a ribbon in the decorated replay program are its word** when the replay of the starts reproduces
the ribbons (Lemmas 14.23 and 14.34). -/
theorem ribbonLetters_of_history {p : MacroState} (h : p.StartsHistory) {e : ℕ} (he : e ∈ p.1.ribbonNames) :
    ((ribbonProgram p).word (wrapperAddr p e)).map Prod.fst = macroWord p.1 e := by
  obtain ⟨W, hW, hist⟩ := h
  have hw := word_wrapperAddr p [] he
  rw [List.append_nil] at hw
  rw [hw]
  have hfst : ((realProgram p).word (tableAddr' (labelTable p).2 e)).map Prod.fst =
      (((realProgram p).word (tableAddr' (labelTable p).2 e)).map DecoLetter.erase).map Prod.fst := by
    rw [List.map_map]
    rfl
  rw [hfst, word_realProgram, replay_startLetter hW hist he]
  exact hist e he

/-- **The port segments of a node read the words at its ports** when the replay of the starts reproduces the
ribbons. -/
theorem portSegsZero_segLetter {p : MacroState} (h : p.StartsHistory) (wf : p.1.WellFormed) {v : MacroVertex}
    (hv : v ∈ p.1.2.2) (extra : DecoProgram) :
    List.Forall₂ (SegLetter (ribbonProgram p ++ extra) p) (portSegsZero p v)
      (v.2.flatMap (portWord (macroWord p.1))) := by
  have hport : ∀ q ∈ v.2, List.Forall₂ (SegLetter (ribbonProgram p ++ extra) p)
      (portSegsAt (fun a => occSegs (ribbonProgram p) a fun _ => 0) (wrapperAddr p) q)
      (portWord (macroWord p.1) q) := by
    intro q hq
    have hrib := forall₂_segLetter_ribbon p extra q.1
    rw [ribbonLetters_of_history h (wf.ports v hv q hq)] at hrib
    unfold portSegsAt portWord
    cases hq2 : q.2
    · simpa [hq2] using hrib
    · simpa [hq2] using forall₂_segLetter_dualSegs hrib
  have key : ∀ l : List (ℕ × Bool), (∀ q ∈ l, List.Forall₂ (SegLetter (ribbonProgram p ++ extra) p)
      (portSegsAt (fun a => occSegs (ribbonProgram p) a fun _ => 0) (wrapperAddr p) q)
      (portWord (macroWord p.1) q)) →
      List.Forall₂ (SegLetter (ribbonProgram p ++ extra) p)
        (l.flatMap (portSegsAt (fun a => occSegs (ribbonProgram p) a fun _ => 0) (wrapperAddr p)))
        (l.flatMap (portWord (macroWord p.1))) := by
    intro l
    induction l with
    | nil => exact fun _ => .nil
    | cons q l ih =>
        intro hl
        rw [List.flatMap_cons, List.flatMap_cons]
        exact List.rel_append (hl q List.mem_cons_self) (ih fun q' hq' => hl q' (List.mem_cons_of_mem _ hq'))
  exact key v.2 hport

/-- **The labels of the ports of a node are the labels of the nodes of its port segments**, with their orientations
and directions. -/
theorem portLabels_eq_portSegsZero {p : MacroState} (wf : p.1.WellFormed) {v : MacroVertex} (hv : v ∈ p.1.2.2) :
    v.2.flatMap (portLabels p) =
      (portSegsZero p v).map fun s => ((some (nodeLabel p s.1), s.2.1, s.2.2.1) : LabelSeg) := by
  unfold portSegsZero
  rw [List.map_flatMap]
  refine List.flatMap_congr fun q hq => ?_
  have hrib := occs_ribbon_labels p (wf.ports v hv q hq)
  have hocc : occSegs (ribbonProgram p) (wrapperAddr p q.1) (fun _ => 0) =
      ((ribbonProgram p).occs (wrapperAddr p q.1)).map fun x => (x.1, x.2, x.2, 0) := by
    unfold occSegs
    exact List.ext_getElem (by simp) fun i h₁ h₂ => by simp
  unfold portLabels portSegsAt
  cases hq2 : q.2
  · simp only [Bool.false_eq_true, ↓reduceIte, hocc, List.map_map, Function.comp_def]
    rw [← hrib]
  · simp only [↓reduceIte, hocc]
    rw [← hrib]
    simp [dualLabels, dualSegs, List.map_reverse, List.map_map, Function.comp_def, LabelSeg.dual]

/-- A segment reading a letter, read with the orientation flipped by `ψ`, reads the letter flipped by `ψ`. -/
theorem segLetter_flip {P : DecoProgram} {p : MacroState} {s : ℕ × Bool × Bool × ℕ} {c : Letter}
    (h : SegLetter P p s c) (ψ : Bool) (o d' : Bool) (n : ℕ) (ho : o = (s.2.1 != ψ)) :
    SegLetter P p (s.1, o, d', n) (letterFlip ψ c) := by
  cases ψ
  · have ho' : o = s.2.1 := by simpa using ho
    subst ho'
    exact h
  · have ho' : o = !s.2.1 := by simpa using ho
    subst ho'
    exact segLetter_dual h

/-- The node of a port segment is a leaf occurrence of its ribbon. -/
theorem mem_portSegsZero {p : MacroState} {v : MacroVertex} {s : ℕ × Bool × Bool × ℕ} (hs : s ∈ portSegsZero p v) :
    ∃ q ∈ v.2, ∃ x ∈ (ribbonProgram p).occs (wrapperAddr p q.1), s.1 = x.1 := by
  unfold portSegsZero at hs
  obtain ⟨q, hq, hsq⟩ := List.mem_flatMap.mp hs
  refine ⟨q, hq, ?_⟩
  have hocc : occSegs (ribbonProgram p) (wrapperAddr p q.1) (fun _ => 0) =
      ((ribbonProgram p).occs (wrapperAddr p q.1)).map fun x => (x.1, x.2, x.2, 0) := by
    unfold occSegs
    exact List.ext_getElem (by simp) fun i h₁ h₂ => by simp
  unfold portSegsAt at hsq
  split_ifs at hsq
  · simp only [hocc, dualSegs, List.mem_reverse, List.mem_map] at hsq
    obtain ⟨s', ⟨x, hx, rfl⟩, rfl⟩ := hsq
    exact ⟨x, hx, rfl⟩
  · simp only [hocc] at hsq
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hsq
    exact ⟨x, hx, rfl⟩

/-- **The port keys of the decorated replay are those of the port segments**, whatever the ranks. -/
theorem portKeys_derived {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L}
    (NT : NodeTables R.signature) (dd : MacroState → RecipeDatum) (p : MacroState) (v : MacroVertex) :
    (v.2.flatMap ((derivedDeco NT dd).portSegs p)).map segKey = (portSegsZero p v).map segKey := by
  unfold portSegsZero
  rw [List.map_flatMap, List.map_flatMap]
  refine List.flatMap_congr fun q _ => map_segKey_portSegsAt q ?_
  show (derivedSegs NT dd p (wrapperAddr p q.1)).map segKey =
    (occSegs (ribbonProgram p) (wrapperAddr p q.1) fun _ => 0).map segKey
  rw [derivedSegs_wrapperAddr, map_segKey_occSegs, map_segKey_occSegs, occs_compressDeco_wrapperAddr]

/-! ## The copies of the recipe words -/

/-- **A copy of a letter of a recipe word reads it with the label of its segment** in the compiled program of a
datum giving the word as many segments as letters. -/
theorem decoWordAt_chainOccs {p : MacroState} (d : RecipeDatum) {w : ℕ} (hw : w ∈ recipeAddrs p)
    (hlen : (d.segs w).length = (p.1.1.word w).length) {i : ℕ} (hi : i < (p.1.1.word w).length) :
    decoWordAt (compressDeco (derivedProg fun _ => d) wrapperAddr p) ((chainOccs p w).getD i (0, false)).1
      ((chainOccs p w).getD i (0, false)).2 =
        [((p.1.1.word w)[i], nodeLabel p ((d.segs w).getD i (0, false, false, 0)).1, [])] := by
  have hlt : (derivedChains p d).2 w < (derivedChains p d).1.length := (chainsInv_derived p d).lt w
  have hocc : (compressDeco (derivedProg (fun _ => d)) wrapperAddr p).occs ((derivedChains p d).2 w) =
      chainOccs p w := by
    show (compressDeco (derivedProg (fun _ => d)) wrapperAddr p).occs (derivedRa (fun _ => d) p w) = chainOccs p w
    rw [occs_compressDeco_derived (fun _ => d) p (derivedRa_lt_derivedProg (fun _ => d) p w),
      occs_derivedProg (fun _ => d) p (i := derivedRa (fun _ => d) p w) hlt]
    show (derivedChains p d).1.occs ((derivedChains p d).2 w) = chainOccs p w
    unfold chainOccs
    rw [derivedChains_snd p d, occs_derivedChains p d]
  have hF := forall₂_occs_word (plain_compressDeco (addrOf := wrapperAddr) (plain_derivedProg (fun _ => d) p))
    ((derivedChains p d).2 w)
  rw [hocc, show (derivedChains p d).2 w = derivedRa (fun _ => d) p w from rfl, word_derivedRa (fun _ => d) p hw,
    recipeLabelled_eq_zipWith p _ w hlen] at hF
  have hlo : i < (chainOccs p w).length := by
    rw [hF.length_eq]
    simp [hlen, hi]
  have h := List.forall₂_iff_get.mp hF
  have e := h.2 i hlo (by rw [← hF.length_eq]; exact hlo)
  simp only [List.get_eq_getElem, List.getElem_map, List.getElem_zipWith] at e
  rw [List.getD_eq_getElem _ _ hlo, List.getD_eq_getElem _ _ (by omega)]
  exact e

/-- **The owner reading an address is its owner** when the owners read their own addresses. -/
theorem addrOwner_eq {p : MacroState} (hnd : (recipeAddrsOf p.1.2.2).Nodup) {v : MacroVertex} (hv : v ∈ p.1.2.2)
    {r : SymPlGH.Record.Direct.Expr} (hr : v.1 = .inr r) {a : ℕ} (ha : a ∈ r.addresses) : addrOwner p a = some v := by
  have hpv : a ∈ ownerAddrs v := by simp [ownerAddrs, hr, ha]
  unfold addrOwner
  cases hfind : p.1.2.2.find? (fun v => (ownerAddrs v).contains a) with
  | none =>
      have h := List.find?_eq_none.mp hfind v hv
      simp only [List.contains_iff_mem] at h
      exact absurd hpv (by simpa using h)
  | some u =>
      have hu := List.mem_of_find?_eq_some hfind
      have hpu : a ∈ ownerAddrs u := by simpa using List.find?_some hfind
      congr 1
      by_contra hne
      obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hu
      have hnd' := hnd
      unfold recipeAddrsOf at hnd'
      rw [hl, List.flatMap_append, List.flatMap_cons] at hnd'
      rw [hl] at hv
      rcases List.mem_append.mp hv with h | h
      · exact List.disjoint_of_nodup_append hnd' (List.mem_flatMap.mpr ⟨v, h, hpv⟩)
          (List.mem_append_left _ hpu)
      · rcases List.mem_cons.mp h with h | h
        · exact hne h.symm
        · exact List.disjoint_of_nodup_append (List.nodup_append.mp hnd').2.1 hpu
            (List.mem_flatMap.mpr ⟨v, h, hpv⟩)

/-! ## The first port and the first letter of a strand -/

section Strands

variable {ws : WordProgram} {r : SymPlGH.Record.Direct.Expr}

/-- A defined port index is a target position linked to the letter. -/
theorem portIndex_some {x : ℕ × ℕ} {k : ℕ} (h : portIndex listOne tsrc ws r x = some k) :
    ∃ y b, (r.tgtPos ws)[k]? = some (y, b) ∧ r.Linked ws listOne tsrc x y := by
  unfold portIndex at h
  simpa using List.find?_some h

/-- An undefined port index means no target position is linked to the letter. -/
theorem portIndex_none {x : ℕ × ℕ} (h : portIndex listOne tsrc ws r x = none) {k : ℕ} {y : ℕ × ℕ} {b : Bool}
    (hk : (r.tgtPos ws)[k]? = some (y, b)) : ¬ r.Linked ws listOne tsrc x y := by
  unfold portIndex at h
  have hk' : k < (r.tgtPos ws).length := (List.getElem?_eq_some_iff.mp hk).1
  have := List.find?_eq_none.mp h k (List.mem_range.mpr hk')
  simp only [decide_eq_true_eq, not_exists, not_and] at this
  exact this y b hk

open Classical in
/-- The first port of a strand is a function of the strand. -/
theorem portIndex_congr {x x' : ℕ × ℕ} (h : r.Linked ws listOne tsrc x x') :
    portIndex listOne tsrc ws r x = portIndex listOne tsrc ws r x' := by
  unfold portIndex
  congr 1
  funext k
  refine decide_eq_decide.mpr ⟨fun ⟨y, b, h1, h2⟩ => ⟨y, b, h1, ?_⟩, fun ⟨y, b, h1, h2⟩ => ⟨y, b, h1, ?_⟩⟩
  · exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h) h2
  · exact Relation.EqvGen.trans _ _ _ h h2

open Classical in
/-- The strand representative is a position linked to the letter. -/
theorem strandRep_spec {x : ℕ × ℕ} (hx : x ∈ r.addresses.flatMap (Expr.posWord ws)) :
    strandRep listOne tsrc ws r x ∈ r.addresses.flatMap (Expr.posWord ws) ∧
      r.Linked ws listOne tsrc x (strandRep listOne tsrc ws r x) := by
  unfold strandRep
  cases h : (r.addresses.flatMap (Expr.posWord ws)).find? (fun y => decide (r.Linked ws listOne tsrc x y)) with
  | none =>
      have := List.find?_eq_none.mp h x hx
      simp only [decide_eq_true_eq] at this
      exact absurd (Relation.EqvGen.refl x) this
  | some y =>
      refine ⟨List.mem_of_find?_eq_some h, ?_⟩
      simpa using List.find?_some h

open Classical in
/-- The first letter of a strand is a function of the strand. -/
theorem strandRep_congr {x x' : ℕ × ℕ} (hx : x ∈ r.addresses.flatMap (Expr.posWord ws))
    (h : r.Linked ws listOne tsrc x x') : strandRep listOne tsrc ws r x = strandRep listOne tsrc ws r x' := by
  have e : (fun y => decide (r.Linked ws listOne tsrc x y)) = fun y => decide (r.Linked ws listOne tsrc x' y) := by
    funext y
    exact decide_eq_decide.mpr ⟨fun h2 => Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h) h2,
      fun h2 => Relation.EqvGen.trans _ _ _ h h2⟩
  unfold strandRep
  rw [e]
  cases hf : (r.addresses.flatMap (Expr.posWord ws)).find? (fun y => decide (r.Linked ws listOne tsrc x' y)) with
  | none =>
      have := List.find?_eq_none.mp hf x hx
      simp only [decide_eq_true_eq] at this
      exact absurd (Relation.EqvGen.symm _ _ h) this
  | some y => rfl

end Strands

/-! ## The owners -/

section Owners

variable {p : MacroState} (hF : SegFacts listOne tsrc p) {v : MacroVertex} (hv : v ∈ p.1.2.2)
  {r : SymPlGH.Record.Direct.Expr} (hr : v.1 = .inr r)

include hF hv hr

/-- A labelling typing an owner recipe as `ownerLab` asks exists. -/
theorem exists_ownerLab : ∃ lab : ℕ → List LabelSeg, r.LabelTyped lab p.1.1 listOne tsrc ∧ r.lblSrc lab = [] ∧
    r.lblTgt lab = v.2.flatMap (portLabels p) ∧
    (r.addresses.Nodup → r.TablesOnce p.1.1 listOne tsrc → r.Typed p.1.1 →
      Expr.TablesContinue p.1.1 listOne tsrc r → Expr.OutStarts p.1.1 listOne tsrc lab r) := by
  obtain ⟨lab, hL, hs, ht⟩ := hF.labels v hv r hr
  by_cases hc : r.addresses.Nodup ∧ r.TablesOnce p.1.1 listOne tsrc ∧ r.Typed p.1.1 ∧
      Expr.TablesContinue p.1.1 listOne tsrc r
  · obtain ⟨lab', hL', hs', ht', hO⟩ := Expr.exists_outStarts lab hc.1 hc.2.1 hc.2.2.1 hc.2.2.2 hL
    exact ⟨lab', hL', hs'.trans hs, ht'.trans ht, fun _ _ _ _ => hO⟩
  · exact ⟨lab, hL, hs, ht, fun h1 h2 h3 h4 => absurd ⟨h1, h2, h3, h4⟩ hc⟩

/-- **The labelling of an owner types its recipe** from the empty word to the labels of its ports. -/
theorem ownerLab_spec : r.LabelTyped (ownerLab listOne tsrc p v) p.1.1 listOne tsrc ∧
    r.lblSrc (ownerLab listOne tsrc p v) = [] ∧ r.lblTgt (ownerLab listOne tsrc p v) = v.2.flatMap (portLabels p) := by
  have h := Classical.epsilon_spec (exists_ownerLab hF hv hr)
  simp only [ownerLab, hr]
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- **Under the labelling of an owner its strands meeting no port start at their chosen ends** (Lemma 14.34: the chosen
start of a strand carries a variable), when its recipe reads each address once, is typed and its tables continue every
letter once and continue their letters. -/
theorem ownerLab_outStarts (hnd : r.addresses.Nodup) (hT : r.TablesOnce p.1.1 listOne tsrc) (hTy : r.Typed p.1.1)
    (hC : Expr.TablesContinue p.1.1 listOne tsrc r) :
    Expr.OutStarts p.1.1 listOne tsrc (ownerLab listOne tsrc p v) r := by
  have h := Classical.epsilon_spec (exists_ownerLab hF hv hr)
  simp only [ownerLab, hr]
  exact h.2.2.2 hnd hT hTy hC

end Owners

/-! ## The statements -/

section Statements

variable {p : MacroState} (hF : SegFacts listOne tsrc p) (rk : ℕ → ℕ → ℕ)
  (m : MacroVertex → ℕ × Bool × Bool × ℕ → AccTerm) (cuts : List (ℕ × ℕ))

include hF

/-- **Every segment of a recipe word reads its letter** in the compiled program of the datum (Lemma 14.34). -/
theorem segLetter_terminalSegs {v : MacroVertex} (hv : v ∈ p.1.2.2) {r : SymPlGH.Record.Direct.Expr}
    (hr : v.1 = .inr r) {a : ℕ} (ha : a ∈ r.addresses) :
    List.Forall₂
      (SegLetter (compressDeco (derivedProg fun _ => ⟨terminalSegs listOne tsrc rk p, m, cuts⟩) wrapperAddr p) p)
      (terminalSegs listOne tsrc rk p a) (p.1.1.word a) := by
  set d : RecipeDatum := ⟨terminalSegs listOne tsrc rk p, m, cuts⟩ with hd
  obtain ⟨hLT, -, hTgtL⟩ := ownerLab_spec hF hv hr
  have hTy : r.Typed p.1.1 := (hF.words v hv r hr).1
  have hTgtW : r.tgt p.1.1 = v.2.flatMap (portWord (macroWord p.1)) := (hF.words v hv r hr).2.2
  have hC := hF.tables v hv r hr
  have hsegs : ∀ a' ∈ r.addresses, terminalSegs listOne tsrc rk p a' = (Expr.posWord p.1.1 a').map fun x =>
      ((letterKey listOne tsrc p v r x).1, (letterKey listOne tsrc p v r x).2.1,
        (letterKey listOne tsrc p v r x).2.2, rk x.1 x.2) := by
    intro a' ha'
    simp only [terminalSegs, addrOwner_eq hF.nodup hv hr ha', hr]
  obtain ⟨extra, hext⟩ := prog_eq_ribbonProgram_append (fun _ => d) p
  -- the key of every letter of the owner reads it
  have key : ∀ x ∈ r.addresses.flatMap (Expr.posWord p.1.1), ∀ n : ℕ,
      SegLetter (compressDeco (derivedProg fun _ => d) wrapperAddr p) p
        ((letterKey listOne tsrc p v r x).1, (letterKey listOne tsrc p v r x).2.1,
          (letterKey listOne tsrc p v r x).2.2, n) (Expr.letterOf p.1.1 x) := by
    intro x hx n
    cases hk : portIndex listOne tsrc p.1.1 r x with
    | some k =>
        obtain ⟨y, b, hy, hxy⟩ := portIndex_some hk
        obtain ⟨φ, hl, hw⟩ := Expr.labLetter_of_linked p.1.1 listOne tsrc (ownerLab listOne tsrc p v) hLT hTy hC hxy
        have hlk : (v.2.flatMap (portLabels p))[k]? =
            some (LabelSeg.flip b (Expr.labOf (ownerLab listOne tsrc p v) y)) := by
          rw [← hTgtL, Expr.lblTgt_eq p.1.1 listOne tsrc _ r hLT, List.getElem?_map, hy]
          rfl
        rw [portLabels_eq_portSegsZero hF.wf hv, List.getElem?_map] at hlk
        obtain ⟨s, hs, hseq⟩ := Option.map_eq_some_iff.mp hlk
        have hwk : (v.2.flatMap (portWord (macroWord p.1)))[k]? =
            some (letterFlip b (Expr.letterOf p.1.1 y)) := by
          rw [← hTgtW, Expr.tgt_eq p.1.1 r, List.getElem?_map, hy]
          rfl
        have hps := portSegsZero_segLetter hF.history hF.wf hv extra
        have hk1 : k < (portSegsZero p v).length := (List.getElem?_eq_some_iff.mp hs).1
        have hk2 : k < (v.2.flatMap (portWord (macroWord p.1))).length := (List.getElem?_eq_some_iff.mp hwk).1
        have hsk := hps.get hk1 hk2
        simp only [List.get_eq_getElem, (List.getElem?_eq_some_iff.mp hs).2,
          (List.getElem?_eq_some_iff.mp hwk).2] at hsk
        rw [← hext] at hsk
        have hgs : (portSegsZero p v).getD k (0, false, false, 0) = s := by
          rw [List.getD_eq_getElem _ _ hk1]
          exact (List.getElem?_eq_some_iff.mp hs).2
        simp only [letterKey, hk]
        rw [hgs, hw, show letterFlip φ (Expr.letterOf p.1.1 y) =
          letterFlip (φ != b) (letterFlip b (Expr.letterOf p.1.1 y)) by
            rw [letterFlip_letterFlip]; cases φ <;> cases b <;> rfl]
        refine segLetter_flip hsk (φ != b) _ _ n ?_
        have h1 := congrArg (fun z : LabelSeg => z.2.1) hseq
        rw [hl]
        simp only [LabelSeg.flip] at h1 ⊢
        cases φ <;> cases b <;> simp_all [LabelSeg.dual]
    | none =>
        obtain ⟨hyR, hxy⟩ := strandRep_spec (listOne := listOne) (tsrc := tsrc) hx
        have hky : portIndex listOne tsrc p.1.1 r (strandRep listOne tsrc p.1.1 r x) = none := by
          rw [← portIndex_congr hxy]; exact hk
        have hyy : strandRep listOne tsrc p.1.1 r (strandRep listOne tsrc p.1.1 r x) =
            strandRep listOne tsrc p.1.1 r x := (strandRep_congr hx hxy).symm
        obtain ⟨φ, hl, hw⟩ := Expr.labLetter_of_linked p.1.1 listOne tsrc (ownerLab listOne tsrc p v) hLT hTy hC hxy
        obtain ⟨a', ha', hy'⟩ := List.mem_flatMap.mp hyR
        obtain ⟨i', hi', hyi⟩ := List.mem_map.mp hy'
        rw [List.mem_range] at hi'
        have hlen : (d.segs a').length = (p.1.1.word a').length := by
          simp [hd, hsegs a' ha', Expr.length_posWord]
        have hc := decoWordAt_chainOccs d (recipeAddrs_of_owner hv hr ha') hlen hi'
        have hdi : (d.segs a').getD i' (0, false, false, 0) =
            ((letterKey listOne tsrc p v r (a', i')).1, (letterKey listOne tsrc p v r (a', i')).2.1,
              (letterKey listOne tsrc p v r (a', i')).2.2, rk a' i') := by
          simp [hd, hsegs a' ha', Expr.posWord, List.getD_eq_getElem?_getD, hi']
        rw [hdi] at hc
        rw [← hyi] at hky hyy hl hw
        have hky' : (letterKey listOne tsrc p v r (a', i')).1 = ((chainOccs p a').getD i' (0, false)).1 := by
          simp only [letterKey, hky, hyy]
        rw [hky'] at hc
        have hsy : SegLetter (compressDeco (derivedProg fun _ => d) wrapperAddr p) p
            (((chainOccs p a').getD i' (0, false)).1, ((chainOccs p a').getD i' (0, false)).2, false, 0)
            (Expr.letterOf p.1.1 (a', i')) := by
          show decoWordAt _ _ _ = _
          rw [hc]
          simp [Expr.letterOf, List.getElem?_eq_getElem hi']
        simp only [letterKey, hk]
        rw [← hyi]
        dsimp only
        rw [hw]
        refine segLetter_flip hsy φ _ _ n ?_
        rw [hl]
        simp only [LabelSeg.flip]
        cases φ <;> simp [LabelSeg.dual]
  rw [hsegs a ha]
  conv_rhs => rw [← Expr.map_posWord_getD p.1.1 a p.1.1.word (0, false) rfl]
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  exact List.forall₂_same.mpr fun x hx => key x (List.mem_flatMap.mpr ⟨a, ha, hx⟩) _

/-- **The keys of the target of an owner recipe are the keys of its ports** (Lemmas 14.34 and 14.35: the target is the
concatenation of the ordered port words, and typing an owner compares the address, the orientation
and the direction). -/
theorem tgtKeys_terminal {v : MacroVertex} (hv : v ∈ p.1.2.2) {r : SymPlGH.Record.Direct.Expr}
    (hr : v.1 = .inr r) :
    (r.tgtPos p.1.1).map (fun xb => if xb.2 then ((letterKey listOne tsrc p v r xb.1).1,
      !(letterKey listOne tsrc p v r xb.1).2.1, !(letterKey listOne tsrc p v r xb.1).2.2)
      else letterKey listOne tsrc p v r xb.1) = (portSegsZero p v).map segKey := by
  obtain ⟨hLT, -, hTgtL⟩ := ownerLab_spec hF hv hr
  have hTy : r.Typed p.1.1 := (hF.words v hv r hr).1
  have hC := hF.tables v hv r hr
  have hsn : p.strands.Nodup := MacroState.StartsHistory.nodup hF.history
  -- the labels of the target are those of the ports
  have hlab : (r.tgtPos p.1.1).map (fun xb => LabelSeg.flip xb.2 (Expr.labOf (ownerLab listOne tsrc p v) xb.1)) =
      (portSegsZero p v).map fun s => ((some (nodeLabel p s.1), s.2.1, s.2.2.1) : LabelSeg) := by
    rw [← portLabels_eq_portSegsZero hF.wf hv, ← hTgtL, Expr.lblTgt_eq p.1.1 listOne tsrc _ r hLT]
  have hlen : (r.tgtPos p.1.1).length = (portSegsZero p v).length := by
    simpa using congrArg List.length hlab
  refine List.ext_getElem (by simpa using hlen) fun k h₁ h₂ => ?_
  simp only [List.getElem_map]
  have hk : k < (r.tgtPos p.1.1).length := by simpa using h₁
  set yb := (r.tgtPos p.1.1)[k] with hyb
  set s := (portSegsZero p v)[k] with hs
  have hlk := congrArg (fun L => L[k]?) hlab
  simp only [List.getElem?_map, List.getElem?_eq_getElem hk, List.getElem?_eq_getElem (hlen ▸ hk),
    Option.map_some, Option.some.injEq] at hlk
  -- the first port of the strand of the letter
  have hpk : ∃ k', portIndex listOne tsrc p.1.1 r yb.1 = some k' := by
    cases h : portIndex listOne tsrc p.1.1 r yb.1 with
    | some k' => exact ⟨k', rfl⟩
    | none =>
        exact absurd (Relation.EqvGen.refl yb.1)
          (portIndex_none h (List.getElem?_eq_some_iff.mpr ⟨hk, by rw [← hyb]⟩))
  obtain ⟨k', hk'⟩ := hpk
  obtain ⟨y', b', hy', hlink⟩ := portIndex_some hk'
  have hk'l : k' < (r.tgtPos p.1.1).length := (List.getElem?_eq_some_iff.mp hy').1
  have hlk' := congrArg (fun L => L[k']?) hlab
  simp only [List.getElem?_map, hy', List.getElem?_eq_getElem (hlen ▸ hk'l), Option.map_some,
    Option.some.injEq] at hlk'
  obtain ⟨φ, hl, -⟩ := Expr.labLetter_of_linked p.1.1 listOne tsrc (ownerLab listOne tsrc p v) hLT hTy hC hlink
  -- the two ports carry one label, so one letter node
  have hnode : ((portSegsZero p v)[k']'(hlen ▸ hk'l)).1 = s.1 := by
    obtain ⟨q₁, -, x₁, hx₁, e₁⟩ := mem_portSegsZero (List.getElem_mem (hlen ▸ hk'l))
    obtain ⟨q₂, -, x₂, hx₂, e₂⟩ := mem_portSegsZero (List.getElem_mem (hlen ▸ hk))
    rw [e₁, hs, e₂]
    refine nodeLabel_occ_inj p hsn hx₁ hx₂ ?_
    rw [← e₁, ← e₂, ← hs]
    have h1 := congrArg (fun z : LabelSeg => z.1) hlk
    have h2 := congrArg (fun z : LabelSeg => z.1) hlk'
    simp only [LabelSeg.flip] at h1 h2
    have h3 := congrArg (fun z : LabelSeg => z.1) hl
    simp only [LabelSeg.flip] at h3
    split_ifs at h1 h2 h3 <;> simp_all [LabelSeg.dual]
  have hkey : letterKey listOne tsrc p v r yb.1 = (s.1, (Expr.labOf (ownerLab listOne tsrc p v) yb.1).2.1,
      (Expr.labOf (ownerLab listOne tsrc p v) yb.1).2.2) := by
    simp only [letterKey, hk', List.getD_eq_getElem _ _ (hlen ▸ hk'l), hnode]
  rw [hkey]
  have ho := congrArg (fun z : LabelSeg => z.2) hlk
  simp only [LabelSeg.flip] at ho
  simp only [segKey]
  split_ifs at ho ⊢ <;> simp_all [LabelSeg.dual]
/-- The letter key of a joined letter is the key of its partner, flipped by the join. -/
theorem letterKey_of_joins {v : MacroVertex} (hv : v ∈ p.1.2.2) {r : SymPlGH.Record.Direct.Expr}
    (hr : v.1 = .inr r) {x y : ℕ × ℕ} {φ : Bool} (hJ : r.Joins p.1.1 listOne tsrc x y φ) :
    letterKey listOne tsrc p v r x = if φ then ((letterKey listOne tsrc p v r y).1,
      !(letterKey listOne tsrc p v r y).2.1, !(letterKey listOne tsrc p v r y).2.2)
      else letterKey listOne tsrc p v r y := by
  obtain ⟨hLT, -, -⟩ := ownerLab_spec hF hv hr
  have hTy : r.Typed p.1.1 := (hF.words v hv r hr).1
  have hC := hF.tables v hv r hr
  have hxy : r.Linked p.1.1 listOne tsrc x y := Relation.EqvGen.rel _ _ ⟨φ, hJ⟩
  have hl := (Expr.labLetter_of_joins p.1.1 listOne tsrc (ownerLab listOne tsrc p v) r hLT hTy hC x y φ hJ).1
  have hpi := portIndex_congr (listOne := listOne) (tsrc := tsrc) hxy
  have hsr := strandRep_congr (listOne := listOne) (tsrc := tsrc)
    (Expr.joins_mem p.1.1 listOne tsrc r hJ).1 hxy
  unfold letterKey
  rw [hpi, hsr, hl]
  rcases portIndex listOne tsrc p.1.1 r y with _ | k
  · simp only
    generalize (chainOccs p (strandRep listOne tsrc p.1.1 r y).1).getD (strandRep listOne tsrc p.1.1 r y).2
      (0, false) = c
    generalize (Expr.labOf (ownerLab listOne tsrc p v) (strandRep listOne tsrc p.1.1 r y)).2.1 = o'
    generalize Expr.labOf (ownerLab listOne tsrc p v) y = z
    obtain ⟨z1, z2, z3⟩ := z
    obtain ⟨c1, c2⟩ := c
    cases φ <;> cases z2 <;> cases z3 <;> cases o' <;> cases c2 <;> simp [LabelSeg.flip, LabelSeg.dual]
  · simp only
    generalize Expr.labOf (ownerLab listOne tsrc p v) y = z
    obtain ⟨z1, z2, z3⟩ := z
    cases φ <;> cases z2 <;> cases z3 <;> simp [LabelSeg.flip, LabelSeg.dual]

/-- **The segments of an address of an owner in the decorated replay are those of its letters.** -/
theorem derivedSegs_terminal {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L}
    (NT : NodeTables R.signature) {v : MacroVertex} (hv : v ∈ p.1.2.2) {r : SymPlGH.Record.Direct.Expr}
    (hr : v.1 = .inr r) {a : ℕ} (ha : a ∈ r.addresses) :
    derivedSegs NT (fun _ => ⟨terminalSegs listOne tsrc rk p, m, cuts⟩) p
        (derivedRa (fun _ => ⟨terminalSegs listOne tsrc rk p, m, cuts⟩) p a) =
      (Expr.posWord p.1.1 a).map fun x => ((letterKey listOne tsrc p v r x).1, (letterKey listOne tsrc p v r x).2.1,
        (letterKey listOne tsrc p v r x).2.2, rk x.1 x.2) := by
  have hsegs : terminalSegs listOne tsrc rk p a = (Expr.posWord p.1.1 a).map fun x =>
      ((letterKey listOne tsrc p v r x).1, (letterKey listOne tsrc p v r x).2.1,
        (letterKey listOne tsrc p v r x).2.2, rk x.1 x.2) := by
    simp only [terminalSegs, addrOwner_eq hF.nodup hv hr ha, hr]
  rw [derivedSegs_derivedRa_eq_segs NT _ p (recipeAddrs_of_owner hv hr ha)
    (by simp [hsegs, Expr.length_posWord])]
  exact hsegs

/-- **Every segment of a recipe word is a letter node** (`RecipeLaws.oneLetter`): a letter of a ribbon or a copied
letter of a recipe word. -/
theorem oneLetter_terminal {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L}
    (NT : NodeTables R.signature) {v : MacroVertex} (hv : v ∈ p.1.2.2) {r : SymPlGH.Record.Direct.Expr}
    (hr : v.1 = .inr r) {a : ℕ} (ha : a ∈ r.addresses) :
    ∀ s ∈ derivedSegs NT (fun _ => ⟨terminalSegs listOne tsrc rk p, m, cuts⟩) p
        (derivedRa (fun _ => ⟨terminalSegs listOne tsrc rk p, m, cuts⟩) p a),
      ∃ t, (compressDeco (derivedProg fun _ => ⟨terminalSegs listOne tsrc rk p, m, cuts⟩) wrapperAddr p).node s.1 =
        .letter t := by
  set d : RecipeDatum := ⟨terminalSegs listOne tsrc rk p, m, cuts⟩ with hd
  intro s hs
  rw [derivedSegs_terminal hF rk m cuts NT hv hr ha] at hs
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hs
  have hxr : x ∈ r.addresses.flatMap (Expr.posWord p.1.1) := List.mem_flatMap.mpr ⟨a, ha, hx⟩
  obtain ⟨extra, hext⟩ := prog_eq_ribbonProgram_append (fun _ => d) p
  cases hk : portIndex listOne tsrc p.1.1 r x with
  | some k =>
      obtain ⟨y, b, hy, -⟩ := portIndex_some hk
      have hTgtL := (ownerLab_spec hF hv hr).2.2
      have hlen : (r.tgtPos p.1.1).length = (portSegsZero p v).length := by
        have h := congrArg List.length hTgtL
        rw [Expr.lblTgt_eq p.1.1 listOne tsrc _ r (ownerLab_spec hF hv hr).1, portLabels_eq_portSegsZero hF.wf hv]
          at h
        simpa using h
      have hk1 : k < (portSegsZero p v).length := by
        rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hy).1
      obtain ⟨q, -, x', hx', e'⟩ := mem_portSegsZero (List.getElem_mem hk1)
      obtain ⟨hreal, l, -, hl⟩ := node_realProgram_of_occ p hx'
      refine ⟨l, ?_⟩
      simp only [letterKey, hk, List.getD_eq_getElem _ _ hk1]
      rw [e', hext]
      unfold DecoProgram.node at hl ⊢
      rw [List.getD_append _ _ _ _ (by rw [length_ribbonProgram]; omega)]
      exact hl
  | none =>
      obtain ⟨hyR, -⟩ := strandRep_spec (listOne := listOne) (tsrc := tsrc) hxr
      obtain ⟨a', ha', hy'⟩ := List.mem_flatMap.mp hyR
      obtain ⟨i', hi', hyi⟩ := List.mem_map.mp hy'
      rw [List.mem_range] at hi'
      have hw : a' ∈ recipeAddrs p := recipeAddrs_of_owner hv hr ha'
      have hlt : (derivedChains p d).2 a' < (derivedChains p d).1.length := (chainsInv_derived p d).lt a'
      have hocc : (compressDeco (derivedProg (fun _ => d)) wrapperAddr p).occs ((derivedChains p d).2 a') =
          chainOccs p a' := by
        show (compressDeco (derivedProg (fun _ => d)) wrapperAddr p).occs (derivedRa (fun _ => d) p a') = _
        rw [occs_compressDeco_derived (fun _ => d) p (derivedRa_lt_derivedProg (fun _ => d) p a'),
          occs_derivedProg (fun _ => d) p (i := derivedRa (fun _ => d) p a') hlt]
        show (derivedChains p d).1.occs ((derivedChains p d).2 a') = chainOccs p a'
        unfold chainOccs
        rw [derivedChains_snd p d, occs_derivedChains p d]
      have hlenO : (chainOccs p a').length = (p.1.1.word a').length := by
        have hF' := forall₂_occs_word (plain_compressDeco (addrOf := wrapperAddr) (plain_derivedProg (fun _ => d) p))
          ((derivedChains p d).2 a')
        rw [hocc, show (derivedChains p d).2 a' = derivedRa (fun _ => d) p a' from rfl,
          word_derivedRa (fun _ => d) p hw] at hF'
        rw [hF'.length_eq]
        simp [recipeLabelled]
      have hmem : (chainOccs p a').getD i' (0, false) ∈
          (compressDeco (derivedProg (fun _ => d)) wrapperAddr p).occs ((derivedChains p d).2 a') := by
        rw [hocc, List.getD_eq_getElem _ _ (by omega)]
        exact List.getElem_mem _
      obtain ⟨-, t, ht⟩ := DecoProgram.occs_letter _ _ _ hmem
      refine ⟨t, ?_⟩
      simp only [letterKey, hk]
      rw [← hyi]
      exact ht

omit hF in
/-- Segments related to letters by `SegLetter` read one letter each. -/
theorem segLetter_mem {P : DecoProgram} {p' : MacroState} :
    ∀ {l₁ : List (ℕ × Bool × Bool × ℕ)} {l₂ : List Letter}, List.Forall₂ (SegLetter P p') l₁ l₂ →
      ∀ s ∈ l₁, P.len s.1 = 1 := by
  intro l₁ l₂ h
  induction h with
  | nil => intro s hs; simp at hs
  | cons hab _ ih =>
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hs
      · have h1 := congrArg List.length hab
        simpa using h1
      · exact ih s hs

omit hF in
/-- Segments related to letters by `SegLetter` read decorated words of one letter. -/
theorem segLetter_decoWord {P : DecoProgram} {p' : MacroState} :
    ∀ {l₁ : List (ℕ × Bool × Bool × ℕ)} {l₂ : List Letter}, List.Forall₂ (SegLetter P p') l₁ l₂ →
      ∀ s ∈ l₁, (decoWordAt P s.1 s.2.1).length = 1 := by
  intro l₁ l₂ h
  induction h with
  | nil => intro s hs; simp at hs
  | cons hab _ ih =>
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hs
      · rw [hab]; rfl
      · exact ih s hs

omit hF in
/-- **The first and the last segments of one letter each** read the prefix and the suffix of the decorated word of the
segments. -/
theorem segDecoWord_take_drop {P : DecoProgram} : ∀ {l : List (ℕ × Bool × Bool × ℕ)},
    (∀ s ∈ l, (decoWordAt P s.1 s.2.1).length = 1) → ∀ k,
      segDecoWord P (l.take k) = (segDecoWord P l).take k ∧ segDecoWord P (l.drop k) = (segDecoWord P l).drop k
  | [], _, k => by simp [segDecoWord]
  | s :: l, _, 0 => by simp [segDecoWord]
  | s :: l, h, k + 1 => by
      obtain ⟨ih1, ih2⟩ := segDecoWord_take_drop (l := l) (fun s' hs' => h s' (List.mem_cons_of_mem _ hs')) k
      obtain ⟨y, hy⟩ := List.length_eq_one_iff.mp (h s List.mem_cons_self)
      have e : ∀ l' : List (ℕ × Bool × Bool × ℕ), segDecoWord P (s :: l') = y :: segDecoWord P l' := by
        intro l'
        simp [segDecoWord, hy]
      rw [List.take_succ_cons, List.drop_succ_cons, e, e, ih1, ih2]
      simp

/-- **An owner recipe is typed by the segments of its letters** (`WordsOK`, Lemma 14.34): every word reads its
segments, every occurrence is one of the record at the letters of its words, the leg of a decoder is one segment of one
letter, the fresh outputs of every table are aligned, every cut of a cap cuts its word at a letter of the word, and
every composite joins equal keys. -/
theorem wordsOK_terminal {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L}
    (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (carries : Fin R.signature.coupons → Bool)
    {transportLabel : ℕ} {coreOf : ℕ → Option CoreKind} {chartL : ℕ → Bool}
    (hC : CouponFacts listOne X NT carries transportLabel coreOf chartL p)
    (hcuts : ∀ c ∈ cuts, c.2 < (p.1.1.word c.1).length) {v : MacroVertex} (hv : v ∈ p.1.2.2)
    {r : SymPlGH.Record.Direct.Expr} (hr : v.1 = .inr r) :
    WordsOK NT (compressWords (derivedProg fun _ => ⟨terminalSegs listOne tsrc rk p, m, cuts⟩) wrapperAddr p)
      (derivedRa (fun _ => ⟨terminalSegs listOne tsrc rk p, m, cuts⟩) p)
      (derivedCutsAt (fun _ => ⟨terminalSegs listOne tsrc rk p, m, cuts⟩) p)
      (derivedSegs NT (fun _ => ⟨terminalSegs listOne tsrc rk p, m, cuts⟩) p)
      (compressDeco (derivedProg fun _ => ⟨terminalSegs listOne tsrc rk p, m, cuts⟩) wrapperAddr p) X carries r := by
  set d : RecipeDatum := ⟨terminalSegs listOne tsrc rk p, m, cuts⟩ with hd
  obtain ⟨hLT, -, -⟩ := ownerLab_spec hF hv hr
  have hseg : ∀ a ∈ r.addresses, derivedSegs NT (fun _ => d) p (derivedRa (fun _ => d) p a) =
      (Expr.posWord p.1.1 a).map fun x => ((letterKey listOne tsrc p v r x).1, (letterKey listOne tsrc p v r x).2.1,
        (letterKey listOne tsrc p v r x).2.2, rk x.1 x.2) :=
    fun a ha => derivedSegs_terminal hF rk m cuts NT hv hr ha
  have hword : ∀ a ∈ r.addresses, (compressWords (derivedProg fun _ => d) wrapperAddr p).word
      (derivedRa (fun _ => d) p a) = p.1.1.word a :=
    fun a ha => words_derivedRa (fun _ => d) p (recipeAddrs_of_owner hv hr ha)
  have hletter : ∀ a ∈ r.addresses, List.Forall₂ (SegLetter (compressDeco (derivedProg fun _ => d) wrapperAddr p) p)
      (derivedSegs NT (fun _ => d) p (derivedRa (fun _ => d) p a)) (p.1.1.word a) := by
    intro a ha
    have h := segLetter_terminalSegs hF rk m cuts hv hr ha
    rw [derivedSegs_derivedRa_eq_segs NT _ p (recipeAddrs_of_owner hv hr ha) h.length_eq]
    exact h
  have hdeco : ∀ a ∈ r.addresses, segDecoWord (compressDeco (derivedProg fun _ => d) wrapperAddr p)
      (derivedSegs NT (fun _ => d) p (derivedRa (fun _ => d) p a)) =
        (compressDeco (derivedProg fun _ => d) wrapperAddr p).word (derivedRa (fun _ => d) p a) := by
    intro a ha
    have h := segLetter_terminalSegs hF rk m cuts hv hr ha
    rw [derivedSegs_derivedRa_eq_segs NT _ p (recipeAddrs_of_owner hv hr ha) h.length_eq]
    exact segDecoWord_derivedRa (fun _ => d) p (recipeAddrs_of_owner hv hr ha) h
  have hwithin : ∀ a ∈ r.addresses, a < p.1.1.length := addresses_lt _ r (hF.wf.recipes v hv r hr)
  have hraLt : ∀ a ∈ r.addresses, derivedRa (fun _ => d) p a <
      (compressWords (derivedProg fun _ => d) wrapperAddr p).length := by
    intro a ha
    have h1 : derivedRa (fun _ => d) p a < (derivedProg (fun _ => d) p).length :=
      derivedRa_lt_derivedProg (fun _ => d) p a
    obtain ⟨extra, he⟩ := compressDeco_derived_ext (fun _ => d) p
    simp only [compressWords, eraseDecorated, List.length_mapIdx, he, List.length_append]
    omega
  suffices hsub : ∀ e : SymPlGH.Record.Direct.Expr, (∀ a ∈ e.addresses, a ∈ r.addresses) →
      (∀ c ∈ recipeTriples e, c ∈ recipeTriples r) →
      (∀ x y φ, e.Joins p.1.1 listOne tsrc x y φ → r.Joins p.1.1 listOne tsrc x y φ) →
      e.LabelTyped (ownerLab listOne tsrc p v) p.1.1 listOne tsrc →
      WordsOK NT (compressWords (derivedProg fun _ => d) wrapperAddr p) (derivedRa (fun _ => d) p)
        (derivedCutsAt (fun _ => d) p) (derivedSegs NT (fun _ => d) p)
        (compressDeco (derivedProg fun _ => d) wrapperAddr p) X carries e from
    hsub r (fun _ h => h) (fun _ h => h) (fun _ _ _ h => h) hLT
  intro e
  induction e with
  | coupon l s t =>
      intro hA hT _ _
      have hs : s ∈ r.addresses := hA s (by simp [Expr.addresses])
      have ht : t ∈ r.addresses := hA t (by simp [Expr.addresses])
      have hc : (l, s, t) ∈ recipeTriples r := hT _ (by simp [recipeTriples])
      refine ⟨hdeco s hs, hdeco t ht, fun hl => ?_, fun hl => ?_⟩
      · rw [hC.listOneEq] at hl
        obtain ⟨k, hk1, hk2, hk3, hk4⟩ := hC.occ v hv r hr _ hc hl
        refine ⟨k, by rw [hword s hs, hword t ht]; exact hk1, by rw [hword s hs]; exact hk2,
          by rw [hword t ht]; exact hk3, hk4, fun r' hr' => ?_⟩
        obtain ⟨-, c, y, hwt, -, -⟩ := decoderLeg_spec hr'
        have hne : derivedSegs NT (fun _ => d) p (derivedRa (fun _ => d) p t) ≠ [] := by
          intro h0
          have hl0 := (hletter t ht).length_eq
          rw [h0, List.length_nil, ← hword t ht, hwt] at hl0
          simp at hl0
        refine ⟨(derivedSegs NT (fun _ => d) p (derivedRa (fun _ => d) p t)).dropLast,
          (derivedSegs NT (fun _ => d) p (derivedRa (fun _ => d) p t)).getLast hne,
          (List.dropLast_append_getLast hne).symm, ?_⟩
        have h1 := segLetter_mem (hletter t ht) _ (List.getLast_mem hne)
        simpa [segDecoWord] using h1
      · rw [hC.listOneEq] at hl
        refine freshAligned_route hC.fresh hC.inFlagsEq (fun hh => ?_) fun htr => ?_
        swap
        · -- the old current of a transport is the last piece of its source, its segments one per letter
          obtain ⟨init, c', hsp, hc'⟩ := hC.lasts v hv r hr _ hc htr
          refine ⟨lastPiece_copyRel (copyRel_derivedRa (fun _ => d) p (recipeAddrs_of_owner hv hr hs)) (hwithin s hs)
            hsp hc', fun σ hσ => segLetter_mem (hletter s hs) σ hσ, ?_⟩
          rw [(hletter s hs).length_eq, hword s hs]
        obtain ⟨hne, c', rest, hsp, hc'⟩ := hC.heads v hv r hr _ hc hl hh
        have hcopy := spinePieces_copyRel (copyRel_derivedRa (fun _ => d) p (recipeAddrs_of_owner hv hr ht))
          (hwithin t ht) (hraLt t ht)
        rw [hsp] at hcopy
        obtain ⟨c'', rest'', hrel, -, hsp'⟩ := List.forall₂_cons_left_iff.mp hcopy
        refine ⟨⟨c'', rest'', hsp', by rw [hrel.word]; exact hc'⟩, ?_⟩
        have hne' : derivedSegs NT (fun _ => d) p (derivedRa (fun _ => d) p t) ≠ [] := by
          intro h0
          have hl0 := (hletter t ht).length_eq
          rw [h0, List.length_nil] at hl0
          exact hne (List.eq_nil_of_length_eq_zero hl0.symm)
        obtain ⟨σ', srest, hcons⟩ := List.exists_cons_of_ne_nil hne'
        exact ⟨σ', srest, hcons, segLetter_mem (hletter t ht) σ' (by rw [hcons]; exact List.mem_cons_self)⟩
  | identity w =>
      intro hA _ _ _
      exact hdeco w (hA w (by simp [Expr.addresses]))
  | cup w =>
      intro hA _ _ _
      exact hdeco w (hA w (by simp [Expr.addresses]))
  | cap w =>
      intro hA _ _ _
      have hw := hA w (by simp [Expr.addresses])
      refine ⟨hdeco w hw, fun c hc => ?_⟩
      simp only [derivedCutsAt] at hc
      obtain ⟨q, hq, hqc⟩ := List.mem_filterMap.mp hc
      by_cases hqw : q.1.1 = w
      · rw [ite_eq_left hqw, Option.some.injEq] at hqc
        subst hqc
        dsimp only
        have hqcut : q.1 ∈ cuts := by
          have h := (List.of_mem_zip hq).1
          rwa [hd] at h
        obtain ⟨l1, l2, l3, w1, w2, w3⟩ := forall₂_zip_mem (derivedProg_spec (fun _ => d) p).2 q hq
        rw [hqw] at w1 w2 w3
        set S := derivedSegs NT (fun _ => d) p (derivedRa (fun _ => d) p w) with hS
        have hone := segLetter_decoWord (hletter w hw)
        have hk : q.1.2 < S.length := by
          rw [(hletter w hw).length_eq, ← hqw]
          exact hcuts q.1 hqcut
        obtain ⟨extra, he⟩ := compressDeco_derived_ext (fun _ => d) p
        have hext : ∃ extra',
            compressDeco (derivedProg fun _ => d) wrapperAddr p = derivedProg (fun _ => d) p ++ extra' :=
          ⟨[DecoNode.empty] ++ extra, by rw [he, List.append_assoc]⟩
        have hseg := hdeco w hw
        rw [word_extends hext (derivedRa_lt_derivedProg (fun _ => d) p w),
          word_derivedProg (fun _ => d) p (i := derivedRa (fun _ => d) p w) ((chainsInv_derived p d).lt w)] at hseg
        have hmid :
            segDecoWord (compressDeco (derivedProg fun _ => d) wrapperAddr p) [S.getD q.1.2 (0, false, false, 0)] =
            ((segDecoWord (compressDeco (derivedProg fun _ => d) wrapperAddr p) S).take (q.1.2 + 1)).drop q.1.2 := by
          rw [List.getD_eq_getElem _ _ hk, ← drop_take_succ S hk,
            (segDecoWord_take_drop (fun s hs => hone s (List.mem_of_mem_take hs)) q.1.2).2,
            (segDecoWord_take_drop hone (q.1.2 + 1)).1]
        refine ⟨hk, ?_, ?_, ?_, ?_⟩
        · rw [(segDecoWord_take_drop hone q.1.2).1, hseg, word_extends hext l1, w1]
        · rw [hmid, hseg, word_extends hext l2, w2]
        · rw [(segDecoWord_take_drop hone (q.1.2 + 1)).2, hseg, word_extends hext l3, w3]
        · rw [word_extends hext l2, w2, ← hseg, ← hmid, List.getD_eq_getElem _ _ hk]
          simpa [segDecoWord] using hone _ (List.getElem_mem hk)
      · rw [ite_eq_right hqw] at hqc
        cases hqc
  | comp f g ihf ihg =>
      intro hA hT hJ hL
      refine ⟨ihf (fun a ha => hA a (List.mem_append_left _ ha))
          (fun c hc => hT c (List.mem_append_left _ hc)) (fun x y φ h => hJ x y φ (Or.inl h)) hL.1,
        ihg (fun a ha => hA a (List.mem_append_right _ ha))
          (fun c hc => hT c (List.mem_append_right _ hc)) (fun x y φ h => hJ x y φ (Or.inr (Or.inl h))) hL.2.1, ?_⟩
      have hσ : ∀ a ∈ (Expr.comp f g).addresses, derivedSegs NT (fun _ => d) p (derivedRa (fun _ => d) p a) =
          (Expr.posWord p.1.1 a).map fun x => ((letterKey listOne tsrc p v r x).1,
            (letterKey listOne tsrc p v r x).2.1, (letterKey listOne tsrc p v r x).2.2, rk x.1 x.2) :=
        fun a ha => hseg a (hA a ha)
      rw [segTgt_eq_map p.1.1 _ _ _ f fun a ha => hσ a (List.mem_append_left _ ha),
        segSrc_eq_map p.1.1 _ _ _ g fun a ha => hσ a (List.mem_append_right _ ha)]
      have hlen : (f.tgtPos p.1.1).length = (g.srcPos p.1.1).length := by
        have h := congrArg List.length hL.2.2
        rw [Expr.lblTgt_eq p.1.1 listOne tsrc _ f hL.1, Expr.lblSrc_eq p.1.1 listOne tsrc _ g hL.2.1] at h
        simpa using h
      refine List.ext_getElem (by simpa using hlen) fun k h₁ h₂ => ?_
      simp only [List.getElem_map]
      have hk₁ : k < (f.tgtPos p.1.1).length := by simpa using h₁
      have hk₂ : k < (g.srcPos p.1.1).length := by simpa using h₂
      have hjoin : r.Joins p.1.1 listOne tsrc ((f.tgtPos p.1.1)[k]).1 ((g.srcPos p.1.1)[k]).1
          (((f.tgtPos p.1.1)[k]).2 != ((g.srcPos p.1.1)[k]).2) :=
        hJ _ _ _ (Or.inr (Or.inr ⟨k, _, _, List.getElem?_eq_getElem hk₁, List.getElem?_eq_getElem hk₂, rfl⟩))
      have hkey := letterKey_of_joins hF hv hr hjoin
      generalize ((f.tgtPos p.1.1)[k]) = xa at hkey ⊢
      generalize ((g.srcPos p.1.1)[k]) = yb at hkey ⊢
      obtain ⟨x, a⟩ := xa
      obtain ⟨y, b⟩ := yb
      simp only at hkey ⊢
      rw [hkey]
      cases a <;> cases b <;> simp [dualSeg, segKey]
  | tensor f g ihf ihg =>
      intro hA hT hJ hL
      exact ⟨ihf (fun a ha => hA a (List.mem_append_left _ ha))
          (fun c hc => hT c (List.mem_append_left _ hc)) (fun x y φ h => hJ x y φ (Or.inl h)) hL.1,
        ihg (fun a ha => hA a (List.mem_append_right _ ha))
          (fun c hc => hT c (List.mem_append_right _ hc)) (fun x y φ h => hJ x y φ (Or.inr h)) hL.2⟩

/-- **The owner recipes are typed by the segments of the datum** (`OwnerSegs`, Lemma 14.34): typed by segments, with
no source segment and the keys of the ports at the target. -/
theorem ownerSegs_terminal {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L}
    (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (carries : Fin R.signature.coupons → Bool)
    {transportLabel : ℕ} {coreOf : ℕ → Option CoreKind} {chartL : ℕ → Bool}
    (hC : CouponFacts listOne X NT carries transportLabel coreOf chartL p)
    (hcuts : ∀ c ∈ cuts, c.2 < (p.1.1.word c.1).length) :
    (derivedDeco NT fun _ => ⟨terminalSegs listOne tsrc rk p, m, cuts⟩).OwnerSegs X NT carries p := by
  intro v hv r hr
  set d : RecipeDatum := ⟨terminalSegs listOne tsrc rk p, m, cuts⟩ with hd
  obtain ⟨hLT, hSrc, -⟩ := ownerLab_spec hF hv hr
  have hσ : ∀ a ∈ r.addresses, derivedSegs NT (fun _ => d) p (derivedRa (fun _ => d) p a) =
      (Expr.posWord p.1.1 a).map fun x => ((letterKey listOne tsrc p v r x).1, (letterKey listOne tsrc p v r x).2.1,
        (letterKey listOne tsrc p v r x).2.2, rk x.1 x.2) :=
    fun a ha => derivedSegs_terminal hF rk m cuts NT hv hr ha
  refine ⟨wordsOK_terminal hF rk m cuts X NT carries hC hcuts hv hr, ?_, ?_⟩
  · show r.segSrc (derivedSegs NT (fun _ => d) p) (derivedRa (fun _ => d) p) = []
    rw [segSrc_eq_map p.1.1 _ _ _ r hσ]
    have h := congrArg List.length hSrc
    rw [Expr.lblSrc_eq p.1.1 listOne tsrc _ r hLT] at h
    simp only [List.length_map, List.length_nil] at h
    rw [List.eq_nil_of_length_eq_zero h, List.map_nil]
  · show (r.segTgt (derivedSegs NT (fun _ => d) p) (derivedRa (fun _ => d) p)).map segKey = _
    rw [segTgt_eq_map p.1.1 _ _ _ r hσ, portKeys_derived NT (fun _ => d) p v, ← tgtKeys_terminal hF hv hr,
      List.map_map]
    refine List.map_congr_left fun xb _ => ?_
    obtain ⟨x, b⟩ := xb
    cases b <;> simp [dualSeg, segKey]

end Statements

end SymPlGH.Record.Direct
