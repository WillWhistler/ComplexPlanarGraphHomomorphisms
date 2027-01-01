module

public import SymPlGH.Paper.Section14CompositeBodiesWBClear
public import SymPlGH.Paper.Section14CompositeBodiesWLP
public import SymPlGH.Paper.Section14CompositeBodiesMoveShaded
public import SymPlGH.Paper.Section14RecordMoveWBTermVacContentRecord
public import SymPlGH.Paper.Section14RecordMoveWBTermVacFacesEntries
public import SymPlGH.Paper.Section14RecordMoveWBTermVacInvChain
public import SymPlGH.Paper.Section14RecordMoveWBTermVisitRec
public import SymPlGH.Paper.Section14RecordMoveWBTermMergeRootClose

/-!
# The constructions (C1) at the term of the unshaded bigon (Theorem 14.10, `The content`, `The diagram`; Section 14.10,
Lemma 14.43)

The vacuum step (`Record.vacFull`) writes the emitted vector of the disk (`vacDiskStep`) and juxtaposes the content of
the face beyond with the base vector `β_N` (`vacJuxtStep`). Their critical nodes are composites of a cup, a placed cup
or a gathering map with a tensor product of the map of a stored form and an identity of the letter of a wire or of its
dual, of at most `c` letters (`bodyOK_mcomp_ident`), and the map of the emitted vector applied to a base vector; the
form of `β_N` has the identity of the letter of `N` as its map. The host visit rotates contents and places cups, the
merge juxtaposes as the shaded bigon does and closes. So the term grows the record (`bGrow_wbTerm`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record
open SymPlGH.Decision.Even.Open (OpenKit)

variable {P : PlusData} {Cat : PlusCatalogue P} {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {K : RecordKit}
  {Dc Bc Lc c : ℕ}
variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)
  (hD : 2 + 2 * c ≤ Dc) (hB : 2 + 2 * c ≤ Bc) (hL : 2 * c ≤ Lc) (hw : ∀ w, (Cat.wl (K.wire w)).length ≤ c)

/-- The letters of the letter of a wire. -/
theorem flat_letter_wire (hw : ∀ w, (Cat.wl (K.wire w)).length ≤ c) (b : ℕ) :
    (Cat.flatW [K.wire b]).length ≤ c := by
  simpa [PlusCatalogue.flatW] using hw b

/-- The word of a node of letters read in a record that extends the record. -/
private theorem word_letterNode_at' (ws more : WordProgram) (w : Letter) :
    (ws ++ (WordNode.letter w.1 w.2 :: more)).word ws.length = [w] := by
  rw [show ws ++ (WordNode.letter w.1 w.2 :: more) = (ws ++ [WordNode.letter w.1 w.2]) ++ more by simp,
    WordProgram.word_append _ _ (by simp), SymPlGH.Record.Direct.word_snoc]
  rfl

theorem word_of_extends {s R : Record} (h : s.Extends R) {p : ℕ} (hp : p < s.program.length) :
    R.program.word p = s.program.word p := extends_word h hp

/-! ## The disk -/

include hD hB hL in
/-- **The emitted vector of the disk grows the record**, when the node `pA` spells at most `c` letters and the map of
the form of the disk has the shape. -/
theorem bGrow_vacDiskStep (uTag pA fi : ℕ) (fm : BVForm) (s : Record) (hpA : pA < s.program.length)
    (hwA : (Cat.flatW (s.program.word pA)).length ≤ c) (hfm : fm ∈ s.forms) :
    Record.BGrow Cat leg K Dc Bc Lc c s (vacDiskStep ops uTag pA fi fm s) := by
  obtain ⟨fn, fR, fL, fmap⟩ := fm
  have hdual : ∀ (more : List (WordNode ℕ ℕ)) (R : Record), ({ s with program := s.program ++ (.dual pA :: more) } :
      Record).Extends R → (Cat.flatW (R.program.word s.program.length)).length ≤ c := by
    intro more R hR
    have hlt : s.program.length < (s.program ++ (WordNode.dual pA :: more)).length := by simp
    rw [extends_word hR hlt, efWord_dual _ _ hlt pA hpA (by simp [List.getElem_append_right]),
      length_flatW_dualWord]
    rw [show (s.program ++ (WordNode.dual pA :: more)).word pA = s.program.word pA from
      WordProgram.word_append _ _ hpA]
    exact hwA
  cases fR with
  | none =>
    set n := s.exprs.length
    have hn : (vacDiskStep ops uTag pA fi ⟨fn, none, fL, fmap⟩ s).exprs = s.exprs ++
        [.cup pA, .ident s.program.length, .mtensor fmap (n + 1), .mcomp n (n + 2), .fixed uTag [] [],
          .apply (n + 3) (n + 4)] := by
      simp [vacDiskStep, vacDiskNodes, Record.vacSetForm, Record.vacSetContent, Record.vacPushWords,
        Record.pushExprs_exprs, n]
    have hp : (vacDiskStep ops uTag pA fi ⟨fn, none, fL, fmap⟩ s).program = s.program ++ [.dual pA] := by
      simp [vacDiskStep, Record.vacSetForm, Record.vacSetContent, Record.vacPushWords, Record.pushExprs_program]
    have hf : (vacDiskStep ops uTag pA fi ⟨fn, none, fL, fmap⟩ s).forms = s.forms.map fun h =>
        if h.node = fn then ⟨n + 5, none, none, n + 3⟩ else h := by
      simp [vacDiskStep, Record.vacSetForm, Record.vacSetContent, Record.vacPushWords, Record.pushExprs_forms,
        vacDiskNode, vacDiskMap, n]
    have hx : s.Extends (vacDiskStep ops uTag pA fi ⟨fn, none, fL, fmap⟩ s) := ⟨⟨_, hp⟩, ⟨_, hn⟩⟩
    have hR0 : ({ s with program := s.program ++ [.dual pA] } : Record).Extends
        (vacDiskStep ops uTag pA fi ⟨fn, none, fL, fmap⟩ s) := ⟨⟨[], by simp [hp]⟩, ⟨_, hn⟩⟩
    refine ⟨hx, formShape_of_forms hx fun g hg => ?_, fun Rf hR hF => ?_⟩
    · rw [hf] at hg
      obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hg
      split_ifs
      · right
        have a3 := at_new hn (extends_refl _) (i := 3) (by simp)
        have a5 := at_new hn (extends_refl _) (i := 5) (by simp)
        simp only [List.getElem_cons_succ, List.getElem_cons_zero] at a3 a5
        exact show Record.MapShape Cat c _ (n + 3) from .one a3 trivial
      · exact Or.inl hh
    · have a1 := at_new hn hR (i := 1) (by simp)
      have a2 := at_new hn hR (i := 2) (by simp)
      have a3 := at_new hn hR (i := 3) (by simp)
      have a5 := at_new hn hR (i := 5) (by simp)
      simp only [List.getElem_cons_succ, List.getElem_cons_zero] at a1 a2 a3 a5
      have hwd := hdual [] Rf (extends_trans hR0 hR)
      have hmR := (hF _ hfm).extend (extends_trans hx hR)
      intro j hj1 hj2 hlt e he hce
      rw [hn] at hj2
      simp only [List.length_append, List.length_cons, List.length_nil] at hj2
      have hj1' : n ≤ j := hj1
      have : j = n ∨ j = n + 1 ∨ j = n + 2 ∨ j = n + 3 ∨ j = n + 4 ∨ j = n + 5 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl
      · have := at_new hn hR (i := 0) (by simp); simp only [List.getElem_cons_zero, Nat.add_zero] at this
        rw [this, Option.some.injEq] at he; subst he; exact absurd hce (by simp [ENode.BCritical])
      · rw [a1, Option.some.injEq] at he; subst he; exact absurd hce (by simp [ENode.BCritical])
      · rw [a2, Option.some.injEq] at he; subst he; exact absurd hce (by simp [ENode.BCritical])
      · exact bodyOK_mcomp_ident hD hB hL false a3 (by simpa using a2) a1 hwd hmR hlt
      · have := at_new hn hR (i := 4) (by simp); simp only [List.getElem_cons_succ, List.getElem_cons_zero] at this
        rw [this, Option.some.injEq] at he; subst he; exact absurd hce (by simp [ENode.BCritical])
      · exact bodyOK_apply_shape hD hB hL a5 (.one a3 trivial)
  | some b =>
    set n := s.exprs.length
    have hn : (vacDiskStep ops uTag pA fi ⟨fn, some b, fL, fmap⟩ s).exprs = s.exprs ++
        [.fixedMap (ops.holdTag true b) [s.program.length + 1] [s.program.length + 1], .cup pA, .mtensor n (n + 1),
          .ident s.program.length, .mtensor fmap (n + 3), .mcomp (n + 2) (n + 4),
          .fixed (ops.baseTag b) [] [s.program.length + 1], .apply (n + 5) (n + 6)] := by
      simp [vacDiskStep, vacDiskNodes, Record.vacSetForm, Record.vacSetContent, Record.vacPushWords,
        Record.pushExprs_exprs, n]
    have hp : (vacDiskStep ops uTag pA fi ⟨fn, some b, fL, fmap⟩ s).program =
        s.program ++ (WordNode.dual pA :: [WordNode.letter (K.wire b).1 (K.wire b).2]) := by
      simp [vacDiskStep, Record.vacSetForm, Record.vacSetContent, Record.vacPushWords, Record.pushExprs_program]
    have hf : (vacDiskStep ops uTag pA fi ⟨fn, some b, fL, fmap⟩ s).forms = s.forms.map fun h =>
        if h.node = fn then ⟨n + 7, some b, none, n + 5⟩ else h := by
      simp [vacDiskStep, Record.vacSetForm, Record.vacSetContent, Record.vacPushWords, Record.pushExprs_forms,
        vacDiskNode, vacDiskMap, n]
    have hx : s.Extends (vacDiskStep ops uTag pA fi ⟨fn, some b, fL, fmap⟩ s) := ⟨⟨_, hp⟩, ⟨_, hn⟩⟩
    have hR0 : ({ s with program := s.program ++ (WordNode.dual pA :: [WordNode.letter (K.wire b).1 (K.wire b).2]) } :
        Record).Extends (vacDiskStep ops uTag pA fi ⟨fn, some b, fL, fmap⟩ s) := ⟨⟨[], by simp [hp]⟩, ⟨_, hn⟩⟩
    refine ⟨hx, formShape_of_forms hx fun g hg => ?_, fun Rf hR hF => ?_⟩
    · rw [hf] at hg
      obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hg
      split_ifs
      · right
        have a5 := at_new hn (extends_refl _) (i := 5) (by simp)
        simp only [List.getElem_cons_succ, List.getElem_cons_zero] at a5
        exact show Record.MapShape Cat c _ (n + 5) from .one a5 trivial
      · exact Or.inl hh
    · have a3 := at_new hn hR (i := 3) (by simp)
      have a4 := at_new hn hR (i := 4) (by simp)
      have a5 := at_new hn hR (i := 5) (by simp)
      have a7 := at_new hn hR (i := 7) (by simp)
      simp only [List.getElem_cons_succ, List.getElem_cons_zero, Nat.add_zero] at a3 a4 a5 a7
      have hwd := hdual [WordNode.letter (K.wire b).1 (K.wire b).2] Rf (extends_trans hR0 hR)
      have hmR := (hF _ hfm).extend (extends_trans hx hR)
      intro j hj1 hj2 hlt e he hce
      rw [hn] at hj2
      simp only [List.length_append, List.length_cons, List.length_nil] at hj2
      have hj1' : n ≤ j := hj1
      have : j = n ∨ j = n + 1 ∨ j = n + 2 ∨ j = n + 3 ∨ j = n + 4 ∨ j = n + 5 ∨ j = n + 6 ∨ j = n + 7 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have := at_new hn hR (i := 0) (by simp); simp only [List.getElem_cons_zero, Nat.add_zero] at this
        rw [this, Option.some.injEq] at he; subst he; exact absurd hce (by simp [ENode.BCritical])
      · have := at_new hn hR (i := 1) (by simp); simp only [List.getElem_cons_succ, List.getElem_cons_zero] at this
        rw [this, Option.some.injEq] at he; subst he; exact absurd hce (by simp [ENode.BCritical])
      · have := at_new hn hR (i := 2) (by simp); simp only [List.getElem_cons_succ, List.getElem_cons_zero] at this
        rw [this, Option.some.injEq] at he; subst he; exact absurd hce (by simp [ENode.BCritical])
      · rw [a3, Option.some.injEq] at he; subst he; exact absurd hce (by simp [ENode.BCritical])
      · rw [a4, Option.some.injEq] at he; subst he; exact absurd hce (by simp [ENode.BCritical])
      · exact bodyOK_mcomp_ident hD hB hL false a5 (by simpa using a4) a3 hwd hmR hlt
      · have := at_new hn hR (i := 6) (by simp); simp only [List.getElem_cons_succ, List.getElem_cons_zero] at this
        rw [this, Option.some.injEq] at he; subst he; exact absurd hce (by simp [ENode.BCritical])
      · exact bodyOK_apply_shape hD hB hL a7 (.one a5 trivial)

/-! ## The face beyond -/

theorem pBGrow_vacRotStep (r₀ : Record) (Y : List RItem) (rf : Record × BVForm) :
    PBGrow Cat leg K Dc Bc Lc c rf (vacRotStep ops r₀ Y rf) := by
  by_cases hY : Y = []
  · subst hY
    simp only [vacRotStep, ↓reduceIte]
    exact PBGrow.refl rf
  · rw [vacRotStep_eq ops r₀ hY rf]
    exact (pBGrow_program rf (rf.1.program ++ (dualChain r₀ rf.1.program.length Y).1) ⟨_, rfl⟩).trans
      (pBGrow_rotStep ops (dualChain r₀ rf.1.program.length Y).2 (itemsLetters' r₀ Y)
        (rf.1.vacPushWords (dualChain r₀ rf.1.program.length Y).1, rf.2))

include hD hB hL in
/-- **The juxtaposition of a content with its form and the base vector `β_N` grows the pair**, when the node `pA`
spells at most `c` letters. -/
theorem pBGrow_vacJuxtStep (N pA : ℕ) (rf : Record × BVForm) (hpA : pA < rf.1.program.length)
    (hwA : (Cat.flatW (rf.1.program.word pA)).length ≤ c) :
    PBGrow Cat leg K Dc Bc Lc c rf (vacJuxtStep ops N pA rf) := by
  obtain ⟨r, f₁⟩ := rf
  set n := r.exprs.length
  set gR := ops.gatherR f₁.right f₁.left none (some N)
  set gL := ops.gatherL f₁.right f₁.left none (some N)
  have hn : (vacJuxtStep ops N pA (r, f₁)).1.exprs = r.exprs ++
      [.fixed (ops.baseTag N) [] [pA], .fixedMap (ops.holdTag false N) [pA] [pA],
        .fixedMap (ops.gatherTag f₁.right f₁.left none (some N))
          (wireAddrs r.program.length [gR, gL])
          (wireAddrs (r.program.length + (wireAddrs r.program.length [gR, gL]).length) [f₁.right, f₁.left] ++ [pA]),
        .mtensor f₁.map (n + 1), .mcomp (n + 2) (n + 3), .scalar (ops.gatherConst f₁.right f₁.left none (some N)) (n + 4),
        .juxt f₁.node n] := by
    simp [vacJuxtStep, juxtNodes, Record.pushExprs_exprs, Record.pushExpr, Record.vacPushWords, n, gR, gL]
  have hp : (vacJuxtStep ops N pA (r, f₁)).1.program = r.program ++ wireNodes K ([gR, gL] ++ [f₁.right, f₁.left]) := by
    simp [vacJuxtStep, Record.pushExprs_program, Record.pushExpr, Record.vacPushWords, gR, gL]
  have hfo : (vacJuxtStep ops N pA (r, f₁)).1.forms = r.forms := by
    simp [vacJuxtStep, Record.pushExprs_forms, Record.pushExpr, Record.vacPushWords]
  have hf : (vacJuxtStep ops N pA (r, f₁)).2 = ⟨n + 6, gR, gL, n + 5⟩ := by
    simp [vacJuxtStep, Record.pushExprs_exprs, Record.pushExpr, Record.vacPushWords, n, gR, gL]
  have hx : r.Extends (vacJuxtStep ops N pA (r, f₁)).1 := ⟨⟨_, hp⟩, ⟨_, hn⟩⟩
  refine ⟨hx, formShape_of_forms hx fun g hg => Or.inl (by rw [hfo] at hg; exact hg), fun _ => ?_,
    fun Rf hR _ hm => ?_⟩
  · have a4 := at_new hn (extends_refl _) (i := 4) (by simp)
    have a5 := at_new hn (extends_refl _) (i := 5) (by simp)
    simp only [List.getElem_cons_succ, List.getElem_cons_zero] at a4 a5
    rw [hf]
    exact show Record.MapShape Cat c _ (n + 5) from .scalar a5 (by omega) (.one a4 trivial)
  · have a1 := at_new hn hR (i := 1) (by simp)
    have a3 := at_new hn hR (i := 3) (by simp)
    have a4 := at_new hn hR (i := 4) (by simp)
    simp only [List.getElem_cons_succ, List.getElem_cons_zero] at a1 a3 a4
    have hwR : (Cat.flatW (Rf.program.word pA)).length ≤ c := by
      rw [extends_word (extends_trans hx hR) hpA]; exact hwA
    intro j hj1 hj2 hlt e he hce
    change n ≤ j at hj1
    rw [hn] at hj2
    simp only [List.length_append, List.length_cons, List.length_nil] at hj2
    have : j = n ∨ j = n + 1 ∨ j = n + 2 ∨ j = n + 3 ∨ j = n + 4 ∨ j = n + 5 ∨ j = n + 6 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have := at_new hn hR (i := 0) (by simp); simp only [List.getElem_cons_zero, Nat.add_zero] at this
      rw [this, Option.some.injEq] at he; subst he; exact absurd hce (by simp [ENode.BCritical])
    · rw [a1, Option.some.injEq] at he; subst he; exact absurd hce (by simp [ENode.BCritical])
    · have := at_new hn hR (i := 2) (by simp); simp only [List.getElem_cons_succ, List.getElem_cons_zero] at this
      rw [this, Option.some.injEq] at he; subst he; exact absurd hce (by simp [ENode.BCritical])
    · rw [a3, Option.some.injEq] at he; subst he; exact absurd hce (by simp [ENode.BCritical])
    · exact bodyOK_mcomp_mtensor hD hB hL a4 (by simpa using a3) (hm.extend (extends_trans hx hR)) (.one a1 trivial) hlt
    · have := at_new hn hR (i := 5) (by simp); simp only [List.getElem_cons_succ, List.getElem_cons_zero] at this
      rw [this, Option.some.injEq] at he; subst he; exact absurd hce (by simp [ENode.BCritical])
    · have := at_new hn hR (i := 6) (by simp); simp only [List.getElem_cons_succ, List.getElem_cons_zero] at this
      rw [this, Option.some.injEq] at he; subst he; exact absurd hce (by simp [ENode.BCritical])

include hD hB hL in
/-- **The content of the face beyond after the vacuum step grows the record.** -/
theorem bGrow_vacBeyondStep (r₀ : Record) (N pA fj : ℕ) (fm : BVForm) (Y₁ Y₂ : List RItem) (r : Record)
    (hpA : pA < r.program.length) (hwA : (Cat.flatW (r.program.word pA)).length ≤ c) :
    r.Extends (vacBeyondStep ops r₀ N pA fj fm Y₁ Y₂ r) ∧
      (Record.MapShape Cat c r fm.map → Record.FormShape Cat c r →
        Record.FormShape Cat c (vacBeyondStep ops r₀ N pA fj fm Y₁ Y₂ r)) ∧
      ∀ Rf, (vacBeyondStep ops r₀ N pA fj fm Y₁ Y₂ r).Extends Rf → Record.MapShape Cat c r fm.map →
        Record.FormShape Cat c r → BCritOK Cat leg K Dc Bc Lc Rf r (vacBeyondStep ops r₀ N pA fj fm Y₁ Y₂ r) := by
  have g₁ := pBGrow_vacRotStep (Cat := Cat) (leg := leg) (Dc := Dc) (Bc := Bc) (Lc := Lc) (c := c) ops r₀ Y₁ (r, fm)
  set x₁ := vacRotStep ops r₀ Y₁ (r, fm)
  have hpA₁ : pA < x₁.1.program.length := lt_of_lt_of_le hpA g₁.ext.programLength_le
  have hwA₁ : (Cat.flatW (x₁.1.program.word pA)).length ≤ c := by rw [extends_word g₁.ext hpA]; exact hwA
  have g := (g₁.trans (pBGrow_vacJuxtStep ops hD hB hL N pA x₁ hpA₁ hwA₁)).trans (pBGrow_vacRotStep ops r₀ Y₂ _)
  set rf := vacRotStep ops r₀ Y₂ (vacJuxtStep ops N pA x₁) with hrf
  have hB' : vacBeyondStep ops r₀ N pA fj fm Y₁ Y₂ r = (rf.1.vacSetContent fj rf.2.node).vacSetForm fm.node rf.2 := rfl
  have hE : rf.1.Extends (vacBeyondStep ops r₀ N pA fj fm Y₁ Y₂ r) := ⟨⟨[], by rw [hB']; simp [Record.vacSetForm,
    Record.vacSetContent]⟩, ⟨[], by rw [hB']; simp [Record.vacSetForm, Record.vacSetContent]⟩⟩
  refine ⟨extends_trans g.ext hE, fun hm hF g' hg => ?_, fun Rf hR hm hF => ?_⟩
  · rw [hB'] at hg
    simp only [Record.vacSetForm, Record.vacSetContent, List.mem_map] at hg
    obtain ⟨h, hh, rfl⟩ := hg
    split_ifs
    · exact (g.map hm).extend hE
    · exact (g.forms hF h hh).extend hE
  · intro j hj1 hj2 hlt e he hce
    exact g.step Rf (extends_trans hE hR) hF hm j hj1 (by rw [hB'] at hj2; exact hj2) hlt e he hce

include hD hB hL hw in
/-- **The vacuum step grows the record.** -/
theorem bGrow_vacFull (r : Record) (i : ℕ) : Record.BGrow Cat leg K Dc Bc Lc c r (r.vacFull ops i) := by
  unfold Record.vacFull
  dsimp only
  split
  · exact Record.BGrow.refl r
  · next fm hfm =>
    obtain ⟨hm₁, -⟩ := Record.formOfNode_mem_node hfm
    split
    · exact Record.BGrow.refl r
    · next N _ =>
      have hvt : (r.vacTrees i (K.wire N)).program = r.program ++ vacNodes r.program.length (K.wire N) (r.vacCross i) :=
        vacTrees_program r i (K.wire N)
      have hlen : r.program.length < (r.vacTrees i (K.wire N)).program.length := by
        rw [hvt]; cases r.vacCross i with
        | none => simp [vacNodes]
        | some x => obtain ⟨_, _, b⟩ := x; cases b <;> simp [vacNodes]
      have hword : (r.vacTrees i (K.wire N)).program.word r.program.length = [K.wire N] := by
        rw [hvt]
        cases r.vacCross i with
        | none => exact word_letterNode_at' _ _ _
        | some x => obtain ⟨_, _, b⟩ := x; cases b <;> exact word_letterNode_at' _ _ _
      have g₁ : Record.BGrow Cat leg K Dc Bc Lc c r (r.vacTrees i (K.wire N)) :=
        bGrow_of_same ⟨_, hvt⟩ (vacTrees_exprs r i (K.wire N)) (vacTrees_forms r i (K.wire N))
      have hwA : (Cat.flatW ((r.vacTrees i (K.wire N)).program.word r.program.length)).length ≤ c := by
        rw [hword]; exact flat_letter_wire hw N
      have gD : Record.BGrow Cat leg K Dc Bc Lc c (r.vacTrees i (K.wire N))
          (vacDiskStep ops ops.unitTag r.program.length (r.vacFaceIdx i) fm (r.vacTrees i (K.wire N))) :=
        bGrow_vacDiskStep ops hD hB hL ops.unitTag r.program.length (r.vacFaceIdx i) fm
          (r.vacTrees i (K.wire N)) hlen hwA (by rw [vacTrees_forms]; exact hm₁)
      have g₂ := g₁.trans gD
      split
      · exact g₂
      · next fm₂ hfm₂ =>
        obtain ⟨hm₂, -⟩ := Record.formOfNode_mem_node hfm₂
        set r₂ := vacDiskStep ops ops.unitTag r.program.length (r.vacFaceIdx i) fm (r.vacTrees i (K.wire N))
        have hlen₂ : r.program.length < r₂.program.length := lt_of_lt_of_le hlen gD.ext.programLength_le
        have hwA₂ : (Cat.flatW (r₂.program.word r.program.length)).length ≤ c := by
          rw [extends_word gD.ext hlen, hword]; exact flat_letter_wire hw N
        obtain ⟨hx₃, hf₃, hs₃⟩ := bGrow_vacBeyondStep (Cat := Cat) (leg := leg) (K := K) (Dc := Dc) (Bc := Bc)
          (Lc := Lc) ops hD hB hL r N r.program.length (r.vacFaceIdx (r.graph.vacKb i)) fm₂
          (r.vacSplit i (K.wire N)).1 (r.vacSplit i (K.wire N)).2 r₂ hlen₂ hwA₂
        refine ⟨extends_trans g₂.ext hx₃, fun hF => hf₃ ((hF fm₂ hm₂).extend g₂.ext) (g₂.forms hF),
          fun Rf hR hF => bCritOK_trans hx₃.length_le (g₂.step Rf (extends_trans hx₃ hR) hF)
            (hs₃ Rf hR ((hF fm₂ hm₂).extend g₂.ext) (g₂.forms hF))⟩

/-! ## The host visit and the merge -/

section Visit

theorem bGrow_contentStep (r : Record) (V : WBVisitKeys) (fi : ℕ) (s : Record) :
    Record.BGrow Cat leg K Dc Bc Lc c s (V.contentStep (K := K) r ops fi s) := by
  unfold WBVisitKeys.contentStep
  dsimp only
  split
  · exact ((bGrow_rotItems ops fi _ s).trans (bGrow_cupsAt _ fi _ _)).trans (bGrow_rotItemFace ops _ fi _)
  · exact (bGrow_rotItems ops fi _ s).trans (bGrow_cupsAt _ fi _ _)

theorem bGrow_contentSteps (r : Record) (V : WBVisitKeys) :
    ∀ (l : List ℕ) (s : Record),
      Record.BGrow Cat leg K Dc Bc Lc c s (l.foldl (fun s fi => V.contentStep (K := K) r ops fi s) s)
  | [], s => Record.BGrow.refl s
  | fi :: l, s => (bGrow_contentStep ops r V fi s).trans (bGrow_contentSteps r V l _)

theorem bGrow_visitRecord (r : Record) (V : WBVisitKeys) :
    Record.BGrow Cat leg K Dc Bc Lc c r (V.visitRecord r ops) := by
  unfold WBVisitKeys.visitRecord
  refine Record.BGrow.trans ?_ (bGrow_contentSteps ops r V _ _)
  exact bGrow_of_same ⟨[], by simp⟩ rfl rfl

end Visit

/-- **The host visit grows the record.** -/
theorem bGrow_visitRec
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (r : Record) (i : ℕ) : Record.BGrow Cat leg K Dc Bc Lc c r (Record.visitRec ops r i) := by
  unfold Record.visitRec
  split
  · exact bGrow_visitRecord ops r _
  · exact Record.BGrow.refl r

private theorem pushNodeS_grows' (ws : WordProgram) (acc : Option ℕ) (p : ℕ) (inv : Bool) :
    ∃ more, (pushNodeS ws acc p inv).2 = ws ++ more := by
  rcases acc with _ | P <;> cases inv
  · exact ⟨[], by simp [pushNodeS]⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

private theorem pushAll_grows' (ws : WordProgram) : ∀ l : List (ℕ × Bool), ∃ more, (pushAll ws l).2 = ws ++ more
  | [] => ⟨[], by simp [pushAll]⟩
  | x :: xs => by
    obtain ⟨m₁, h₁⟩ := pushAll_grows' ws xs
    obtain ⟨m₂, h₂⟩ := pushNodeS_grows' (pushAll ws xs).2 (pushAll ws xs).1 x.1 x.2
    exact ⟨m₁ ++ m₂, by simp only [pushAll]; rw [h₂, h₁, List.append_assoc]⟩

section Merge

theorem bGrow_rotBy (s : Record) (fi : ℕ) (l : List (ℕ × Bool)) :
    Record.BGrow Cat leg K Dc Bc Lc c s (s.rotBy ops fi l) := by
  unfold Record.rotBy
  split
  · next p ws hpa =>
    obtain ⟨more, hm⟩ := pushAll_grows' s.program (Record.dualPairs l)
    rw [hpa] at hm
    exact (bGrow_of_same (s := s) (s' := ({ s with program := ws } : Record)) ⟨more, hm⟩ rfl rfl).trans
      (bGrow_rotFace ops _ fi p _)
  · exact Record.BGrow.refl s

include hD hB hL in
theorem bGrow_mgJuxt (s : Record) (fB fD : ℕ) : Record.BGrow Cat leg K Dc Bc Lc c s (s.mgJuxt ops fB fD) :=
  bGrow_sbJuxt ops hD hB hL s fB fD

theorem bGrow_mgClose (s : Record) (fi pos p : ℕ) (inv : Bool) :
    Record.BGrow Cat leg K Dc Bc Lc c s (s.mgClose fi pos p inv) :=
  bGrow_sbClose s fi pos p inv

include hD hB hL in
theorem bGrow_mgContent (r : Record) (i : ℕ) (vis : Bool) :
    Record.BGrow Cat leg K Dc Bc Lc c r (r.mgContent i vis ops) := by
  unfold Record.mgContent
  dsimp only
  refine Record.BGrow.trans ?_ (bGrow_rotBy ops _ _ _)
  split
  · exact (((bGrow_rotBy ops r _ _).trans (bGrow_rotBy ops _ _ _)).trans (bGrow_mgJuxt ops hD hB hL _ _ _)).trans
      (bGrow_mgClose _ _ _ _ _)
  · exact ((bGrow_rotBy ops r _ _).trans (bGrow_rotBy ops _ _ _)).trans (bGrow_mgJuxt ops hD hB hL _ _ _)

include hD hB hL in
theorem bGrow_mergeOp (r : Record) (i : ℕ) (vis : Bool) :
    Record.BGrow Cat leg K Dc Bc Lc c r (r.mergeOp i vis ops) := by
  unfold Record.mergeOp
  exact (bGrow_mgContent ops hD hB hL r i vis).trans (bGrow_of_same ⟨[], by simp [Record.mgBase]⟩ rfl rfl)

theorem bGrow_rootCloseOp (s : Record) (fi pos v : ℕ) (ρ : ℕ × ℕ × Bool) :
    Record.BGrow Cat leg K Dc Bc Lc c s (s.rootCloseOp fi pos v ρ) :=
  (bGrow_mgClose s fi pos ρ.2.1 (!ρ.2.2)).trans (bGrow_of_same ⟨[], by simp [Record.rootCloseOp]⟩ rfl rfl)

include hD hB hL in
/-- **The merge with the dead root closed grows the record.** -/
theorem bGrow_mergeCloseRoot (r : Record) (i : ℕ) (vis : Bool) :
    Record.BGrow Cat leg K Dc Bc Lc c r (r.mergeCloseRoot ops i vis) := by
  unfold Record.mergeCloseRoot
  split
  · split
    · exact (bGrow_mergeOp ops hD hB hL r i vis).trans (bGrow_rootCloseOp _ _ _ _ _)
    · exact bGrow_mergeOp ops hD hB hL r i vis
  · exact bGrow_mergeOp ops hD hB hL r i vis

end Merge

include hD hB hL hw in
/-- **The term of the unshaded bigon grows the record**: the vacuum step, the host visit and the merge with the dead
root closed. -/
theorem bGrow_wbTerm
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (r : Record) (i : ℕ) :
    Record.BGrow Cat leg K Dc Bc Lc c r (let v := Record.vacRec ops r i
      (Record.visitRec ops v i).mergeCloseRoot ops i (v.hasQ i)) :=
  (bGrow_vacFull ops hD hB hL hw r i).trans ((bGrow_visitRec ops _ i).trans (bGrow_mergeCloseRoot ops hD hB hL _ i _))

end SymPlGH.Paper.Section14Composite
