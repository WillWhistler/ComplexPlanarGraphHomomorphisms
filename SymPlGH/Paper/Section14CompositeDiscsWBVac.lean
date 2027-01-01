module

public import SymPlGH.Paper.Section14CompositeDiscsWBClear
public import SymPlGH.Paper.Section14CompositeDiscsWLP
public import SymPlGH.Paper.Section14RecordMoveWBTermVacContentRecord
public import SymPlGH.Paper.Section14RecordMoveWBTermVacFacesEntries
public import SymPlGH.Paper.Section14RecordMoveWBTermVacInvChain
public import SymPlGH.Paper.Section14RecordMoveWBTermVacContentBeyond
public import SymPlGH.Paper.Section14RecordMoveWBTermVacContentSpec

/-!
# The discs at the vacuum step of the unshaded bigon (Theorem 14.10, `The content`; Section 14.10, Lemma 14.43)

The vacuum step (`Record.vacFull`) writes the emitted vector of the disk (`vacDiskStep`): the composite of a cup, or
of a cup placed beside an identity, with the tensor product of the map of the form of the disk and an identity, and
that composite applied to a base vector, a local tensor. The first node of each composite has a part in its port and
the second has discs and legs, since the map of a stored form is not loose; so both critical nodes have their discs.
The content of the face beyond is rotated, juxtaposed with the base vector `β_N` by the gathering map, a local
tensor, and rotated back (`vacBeyondStep`); these steps on a record with a form that is not yet stored grow the pair
(`Record.PDGrow`), the rotations when the sides of the rotations are read and the items of the rotation are nodes of
the program. So the vacuum step grows the record (`dGrow_vacFull`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record
open SymPlGH.Decision.Even.Open (OpenKit)

section Defs

variable {P : PlusData} (Cat : PlusCatalogue P) (dimE : ℕ → ℕ) (K : RecordKit) (wk : ℕ → Word) (m : ℕ)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (bank : Bool → ℕ → Prop)

/-- **A step grows a record with a form that is not yet stored**, read in every final record: it extends the record,
keeps the stored forms and the form banked, and, when the stored forms, the contents and node `0` are not loose and
the map of the form is an earlier node whose map and node are not loose, so are those after the step, and the new
critical nodes are checked. -/
structure Record.PDGrow (x x' : Record × BVForm) : Prop where
  ext : x.1.Extends x'.1
  banked : Banked bank x.1 → x.2.Banked bank → Banked bank x'.1 ∧ x'.2.Banked bank
  step : Banked bank x.1 → x.2.Banked bank → ∀ Rf, x'.1.Extends Rf → Record.DiscHyps Cat dimE K wk m leg Rf →
    DF Rf x.1 → FDF Rf x.1 x.2 → DF Rf x'.1 ∧ FDF Rf x'.1 x'.2 ∧ DCrit Cat K leg Rf x.1 x'.1

end Defs

variable {P : PlusData} {Cat : PlusCatalogue P} {dimE : ℕ → ℕ} {K : RecordKit} {wk : ℕ → Word} {m : ℕ}
  {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {bank : Bool → ℕ → Prop}

/-- New critical nodes checked over two steps. -/
theorem dCrit_trans_wb {Rf a b c : Record} (h₁ : DCrit Cat K leg Rf a b) (h₂ : DCrit Cat K leg Rf b c) :
    DCrit Cat K leg Rf a c := by
  intro j hj1 hj2 hlt e he hce
  by_cases hj : j < b.exprs.length
  · exact h₁ j hj1 hj hlt e he hce
  · exact h₂ j (by omega) hj2 hlt e he hce

theorem Record.PDGrow.refl (x : Record × BVForm) : Record.PDGrow Cat dimE K wk m leg bank x x :=
  ⟨extends_refl x.1, fun hb hf => ⟨hb, hf⟩, fun _ _ _ _ _ hF h => ⟨hF, h, fun _ h1 h2 => absurd h2 (by omega)⟩⟩

theorem Record.PDGrow.trans {x x' x'' : Record × BVForm} (h : Record.PDGrow Cat dimE K wk m leg bank x x')
    (h' : Record.PDGrow Cat dimE K wk m leg bank x' x'') : Record.PDGrow Cat dimE K wk m leg bank x x'' := by
  refine ⟨extends_trans h.ext h'.ext, fun hb hf => h'.banked (h.banked hb hf).1 (h.banked hb hf).2,
    fun hb hf Rf hR hH hF hG => ?_⟩
  obtain ⟨hF', hG', hc⟩ := h.step hb hf Rf (extends_trans h'.ext hR) hH hF hG
  obtain ⟨hF'', hG'', hc'⟩ := h'.step (h.banked hb hf).1 (h.banked hb hf).2 Rf hR hH hF' hG'
  exact ⟨hF'', hG'', dCrit_trans_wb hc hc'⟩

/-- A step that only extends the program grows the pair. -/
theorem pDGrow_program (x : Record × BVForm) (ws : WordProgram) (hws : ∃ more, ws = x.1.program ++ more) :
    Record.PDGrow Cat dimE K wk m leg bank x ({ x.1 with program := ws }, x.2) := by
  obtain ⟨more, hm⟩ := hws
  refine ⟨⟨⟨more, hm⟩, ⟨[], by simp⟩⟩, fun hb hf => ⟨hb, hf⟩, fun _ _ Rf _ _ hF hG => ⟨⟨hF.maps, hF.faces, hF.zero⟩,
    hG, fun j h1 h2 => ?_⟩⟩
  dsimp only at h1 h2; omega

theorem dualWord_length_wb (W : Word) : (WordNode.dualWord W).length = W.length := by
  simp [WordNode.dualWord]

/-! ## The rotation of a form -/

section Rot

variable {Kt : OpenKit} {letters : List ℕ} {Gen : NVal → Prop} (ops : KitFormOps K Kt letters bank Gen)

/-- **The rotation of a node with its form grows the pair**, across a node of the program on the listed letters by
its length, when the sides of the rotations are read. -/
theorem pDGrow_rotStep (hRW : RotReadSpecW Cat dimE wk m leg ops) (x : Record × BVForm) (p k : ℕ)
    (hp : p < x.1.program.length) (hk : k = (x.1.program.word p).length)
    (hon : MagicBlocks.OnWord letters (x.1.program.word p)) :
    Record.PDGrow Cat dimE K wk m leg bank x (rotStep ops p k x) := by
  have hn : (x.1.pushExprs (rotateNodes ops x.1 x.2 p k)).exprs = x.1.exprs ++ rotateNodes ops x.1 x.2 p k :=
    Record.pushExprs_exprs _ _
  have hl5 : (x.1.pushExprs (rotateNodes ops x.1 x.2 p k)).exprs.length = x.1.exprs.length + 5 := by
    rw [hn]; simp [rotateNodes]
  refine ⟨⟨⟨[], by simp [rotStep, Record.pushExprs_program]⟩, ⟨_, hn⟩⟩, fun hb hf => ⟨?_, ?_⟩,
    fun hb hf Rf hR hH hF hG => ?_⟩
  · intro g hg; simp only [rotStep, Record.pushExprs_forms] at hg; exact hb g hg
  · exact rotateForm_banked' (ops := ops) x.1 x.2 p hon hf
  dsimp only [rotStep] at hR ⊢
  have a2 := at_new hn hR (i := 2) (by simp [rotateNodes])
  have a3 := at_new hn hR (i := 3) (by simp [rotateNodes])
  have a4 := at_new hn hR (i := 4) (by simp [rotateNodes])
  simp only [rotateNodes, List.getElem_cons_succ, List.getElem_cons_zero] at a2 a3 a4
  refine ⟨⟨fun g hg => ?_, fun f hf' => ?_, hF.zero⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [Record.pushExprs_forms] at hg; exact hF.old (by rw [hl5]; omega) hg
  · rw [Record.pushExprs_faces] at hf'; exact hF.faces f hf'
  · show x.1.exprs.length + 3 < _
    rw [hl5]; omega
  · exact not_loose_scalar a3 (not_loose_of_kind a2 trivial)
  · exact not_loose_of_kind a4 trivial
  · intro j hj1 hj2 hlt e he hce
    obtain ⟨i, hi, rfl, hie⟩ := new_mem hn hR hj1 hj2 he
    simp only [rotateNodes, List.length_cons, List.length_nil] at hi
    match i, hi, hie with
    | 0, _, hie =>
        simp only [rotateNodes, List.getElem_cons_zero] at hie
        exact absurd (hie ▸ hce) (rotSideNode_not_discCritical _ _ _ _)
    | 1, _, hie =>
        simp only [rotateNodes, List.getElem_cons_succ, List.getElem_cons_zero] at hie
        exact absurd (hie ▸ hce) (rotSideNode_not_discCritical _ _ _ _)
    | 2, _, _ =>
        have hJ := (hlt x.2.map (by have := hG.1; omega)).1 hG.2.1
        exact nodeDisc_rotMap hH.run.typed hH.run.exprLinear hH.shape a2 hJ
          (rotReadSpec_of_W hRW x.1 x.2 p k hp hk hf hon Rf hR hH)
    | 3, _, hie =>
        simp only [rotateNodes, List.getElem_cons_succ, List.getElem_cons_zero] at hie
        exact absurd (hie ▸ hce) (by simp [ENode.DiscCritical])
    | 4, _, hie =>
        simp only [rotateNodes, List.getElem_cons_succ, List.getElem_cons_zero] at hie
        exact absurd (hie ▸ hce) (by simp [ENode.DiscCritical])

theorem vacRotStep_ext (r₀ : Record) (Y : List RItem) (x : Record × BVForm) :
    x.1.Extends (vacRotStep ops r₀ Y x).1 := by
  by_cases hY : Y = []
  · subst hY; simpa [vacRotStep] using extends_refl x.1
  · rw [vacRotStep_eq ops r₀ hY x]
    exact ⟨⟨(dualChain r₀ x.1.program.length Y).1, by simp [Record.pushExprs_program, Record.vacPushWords]⟩,
      ⟨rotateNodes ops (x.1.vacPushWords (dualChain r₀ x.1.program.length Y).1) x.2
        (dualChain r₀ x.1.program.length Y).2 (itemsLetters' r₀ Y), by
          simp [Record.pushExprs_exprs, Record.vacPushWords]⟩⟩

/-- **A rotation of a content with its form by the letters of items grows the pair**, when the items name nodes of an
earlier record, the words of the program after it are on the listed letters, and the sides of the rotations are
read. -/
theorem pDGrow_vacRotStep (hRW : RotReadSpecW Cat dimE wk m leg ops) (r₀ : Record) (Y : List RItem)
    (x : Record × BVForm) (hr₀ : r₀.Extends x.1) (hY : ∀ it ∈ Y, it.node < r₀.program.length)
    (hon : Record.WordsOn letters (vacRotStep ops r₀ Y x).1) :
    Record.PDGrow Cat dimE K wk m leg bank x (vacRotStep ops r₀ Y x) := by
  by_cases hY0 : Y = []
  · subst hY0
    have e : vacRotStep ops r₀ [] x = x := by simp [vacRotStep]
    rw [e]; exact Record.PDGrow.refl x
  have hYn : ∀ it ∈ Y, it.node < x.1.program.length ∧ x.1.program.word it.node = r₀.program.word it.node :=
    fun it hit => ⟨lt_of_lt_of_le (hY it hit) hr₀.programLength_le, extends_word hr₀ (hY it hit)⟩
  obtain ⟨hpl, hpw⟩ := word_dualChain r₀ Y x.1.program hY0 hYn
  rw [vacRotStep_eq ops r₀ hY0 x] at hon ⊢
  set ch := dualChain r₀ x.1.program.length Y with hch
  have g₁ : Record.PDGrow Cat dimE K wk m leg bank x (x.1.vacPushWords ch.1, x.2) :=
    pDGrow_program x (x.1.program ++ ch.1) ⟨_, rfl⟩
  have hp : ch.2 < (x.1.vacPushWords ch.1).program.length := by
    show ch.2 < (x.1.program ++ ch.1).length
    simpa using hpl
  have hk : itemsLetters' r₀ Y = ((x.1.vacPushWords ch.1).program.word ch.2).length := by
    show (Y.flatMap r₀.itemWord).length = ((x.1.program ++ ch.1).word ch.2).length
    rw [hpw, dualWord_length_wb]
  have hon' : MagicBlocks.OnWord letters ((x.1.vacPushWords ch.1).program.word ch.2) := hon _ hp
  exact g₁.trans (pDGrow_rotStep ops hRW (x.1.vacPushWords ch.1, x.2) ch.2 (itemsLetters' r₀ Y) hp hk hon')

/-! ## The juxtaposition with the base vector -/

/-- **The juxtaposition of a content with its form and the base vector `β_N` grows the pair**, when `N` is a wire of
the bank of the left side: the form of `β_N` has the hold map of `N` as its map, and the gathering map, a local tensor,
is composed with the tensor product of the two maps. -/
theorem pDGrow_vacJuxtStep (N pA : ℕ) (x : Record × BVForm) (hN : bank false N) :
    Record.PDGrow Cat dimE K wk m leg bank x (vacJuxtStep ops N pA x) := by
  obtain ⟨r, f₁⟩ := x
  set n := r.exprs.length
  set gR := ops.gatherR f₁.right f₁.left none (some N)
  set gL := ops.gatherL f₁.right f₁.left none (some N)
  have hn : (vacJuxtStep ops N pA (r, f₁)).1.exprs = r.exprs ++
      [.fixed (ops.baseTag N) [] [pA], .fixedMap (ops.holdTag false N) [pA] [pA],
        .fixedMap (ops.gatherTag f₁.right f₁.left none (some N))
          (wireAddrs r.program.length [gR, gL])
          (wireAddrs (r.program.length + (wireAddrs r.program.length [gR, gL]).length) [f₁.right, f₁.left] ++ [pA]),
        .mtensor f₁.map (n + 1), .mcomp (n + 2) (n + 3),
        .scalar (ops.gatherConst f₁.right f₁.left none (some N)) (n + 4), .juxt f₁.node n] := by
    simp [vacJuxtStep, juxtNodes, Record.pushExprs_exprs, Record.pushExpr, Record.vacPushWords, n, gR, gL]
  have hp : (vacJuxtStep ops N pA (r, f₁)).1.program = r.program ++ wireNodes K ([gR, gL] ++ [f₁.right, f₁.left]) := by
    simp [vacJuxtStep, Record.pushExprs_program, Record.pushExpr, Record.vacPushWords, gR, gL]
  have hfo : (vacJuxtStep ops N pA (r, f₁)).1.forms = r.forms := by
    simp [vacJuxtStep, Record.pushExprs_forms, Record.pushExpr, Record.vacPushWords]
  have hfa : (vacJuxtStep ops N pA (r, f₁)).1.faces = r.faces := by
    simp [vacJuxtStep, Record.pushExprs_faces, Record.pushExpr, Record.vacPushWords]
  have hf : (vacJuxtStep ops N pA (r, f₁)).2 = ⟨n + 6, gR, gL, n + 5⟩ := by
    simp [vacJuxtStep, Record.pushExprs_exprs, Record.pushExpr, Record.vacPushWords, n, gR, gL]
  have hl : (vacJuxtStep ops N pA (r, f₁)).1.exprs.length = n + 7 := by rw [hn]; simp [n]
  have hNb : OptBank bank false (some N) := fun b hb => by
    rw [Option.mem_def, Option.some.injEq] at hb; subst hb; exact hN
  refine ⟨⟨⟨_, hp⟩, ⟨_, hn⟩⟩, fun hb hf₁ => ⟨fun g hg => hb g (by rw [hfo] at hg; exact hg), ?_⟩,
    fun hb hf₁ Rf hR hH hF hG => ?_⟩
  · rw [hf]
    exact ⟨ops.gather_bankR _ _ _ _ hf₁.1 hf₁.2 (fun b hb => by simp at hb) hNb,
      ops.gather_bankL _ _ _ _ hf₁.1 hf₁.2 (fun b hb => by simp at hb) hNb⟩
  have a0 := at_new hn hR (i := 0) (by simp)
  have a1 := at_new hn hR (i := 1) (by simp)
  have a2 := at_new hn hR (i := 2) (by simp)
  have a3 := at_new hn hR (i := 3) (by simp)
  have a4 := at_new hn hR (i := 4) (by simp)
  have a5 := at_new hn hR (i := 5) (by simp)
  have a6 := at_new hn hR (i := 6) (by simp)
  simp only [List.getElem_cons_succ, List.getElem_cons_zero, Nat.add_zero] at a0 a1 a2 a3 a4 a5 a6
  dsimp only at hG
  refine ⟨⟨fun g hg => ?_, fun f hf' => ?_, hF.zero⟩, ?_, ?_⟩
  · rw [hfo] at hg; exact hF.old (by rw [hl]; show n ≤ n + 7; omega) hg
  · rw [hfa] at hf'; exact hF.faces f hf'
  · rw [hf]
    refine ⟨by rw [hl]; show n + 5 < n + 7; omega, not_loose_scalar a5 (not_loose_of_kind a4 trivial), ?_⟩
    exact not_loose_juxt a6 hG.2.2 (not_loose_of_kind a0 trivial)
  · intro j hj1 hj2 hlt e he hce
    change n ≤ j at hj1
    rw [hl] at hj2
    have : j = n ∨ j = n + 1 ∨ j = n + 2 ∨ j = n + 3 ∨ j = n + 4 ∨ j = n + 5 ∨ j = n + 6 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [a0, Option.some.injEq] at he; subst he; exact absurd hce (by simp [ENode.DiscCritical])
    · rw [a1, Option.some.injEq] at he; subst he; exact absurd hce (by simp [ENode.DiscCritical])
    · rw [a2, Option.some.injEq] at he; subst he; exact absurd hce (by simp [ENode.DiscCritical])
    · rw [a3, Option.some.injEq] at he; subst he; exact absurd hce (by simp [ENode.DiscCritical])
    · have hBf : Record.Bodied Cat leg K Rf f₁.map := bodied_of_nodeDisc (hlt f₁.map (by have := hG.1; omega)) hG.2.1
      exact nodeDisc_mcomp a4 (by omega) (by omega) (portPos_fixedMap hH.covered a2).1
        (bodied_mtensor a3 (by have := hG.1; omega) (by omega) hBf (portPos_fixedMap hH.covered a1).2)
    · rw [a5, Option.some.injEq] at he; subst he; exact absurd hce (by simp [ENode.DiscCritical])
    · rw [a6, Option.some.injEq] at he; subst he; exact absurd hce (by simp [ENode.DiscCritical])

theorem vacJuxtStep_ext (N pA : ℕ) (x : Record × BVForm) : x.1.Extends (vacJuxtStep ops N pA x).1 := by
  obtain ⟨r, f₁⟩ := x
  set n := r.exprs.length
  set gR := ops.gatherR f₁.right f₁.left none (some N)
  set gL := ops.gatherL f₁.right f₁.left none (some N)
  have hn : (vacJuxtStep ops N pA (r, f₁)).1.exprs = r.exprs ++
      [.fixed (ops.baseTag N) [] [pA], .fixedMap (ops.holdTag false N) [pA] [pA],
        .fixedMap (ops.gatherTag f₁.right f₁.left none (some N))
          (wireAddrs r.program.length [gR, gL])
          (wireAddrs (r.program.length + (wireAddrs r.program.length [gR, gL]).length) [f₁.right, f₁.left] ++ [pA]),
        .mtensor f₁.map (n + 1), .mcomp (n + 2) (n + 3),
        .scalar (ops.gatherConst f₁.right f₁.left none (some N)) (n + 4), .juxt f₁.node n] := by
    simp [vacJuxtStep, juxtNodes, Record.pushExprs_exprs, Record.pushExpr, Record.vacPushWords, n, gR, gL]
  have hp : (vacJuxtStep ops N pA (r, f₁)).1.program = r.program ++ wireNodes K ([gR, gL] ++ [f₁.right, f₁.left]) := by
    simp [vacJuxtStep, Record.pushExprs_program, Record.pushExpr, Record.vacPushWords, gR, gL]
  exact ⟨⟨_, hp⟩, ⟨_, hn⟩⟩

/-! ## The face beyond -/

/-- **The content of the face beyond after the vacuum step**: it extends the record, keeps the forms banked, and,
when the map and the node of its old form are not loose, the record grows. -/
theorem vacBeyond_step (hRW : RotReadSpecW Cat dimE wk m leg ops) (r₀ : Record) (N pA fj : ℕ) (fm : BVForm)
    (Y₁ Y₂ : List RItem) (s : Record) (hr₀ : r₀.Extends s)
    (hY : ∀ it ∈ Y₁ ++ Y₂, it.node < r₀.program.length) (hN : bank false N)
    (hon : Record.WordsOn letters (vacBeyondStep ops r₀ N pA fj fm Y₁ Y₂ s)) :
    s.Extends (vacBeyondStep ops r₀ N pA fj fm Y₁ Y₂ s) ∧
      (Banked bank s → fm.Banked bank → Banked bank (vacBeyondStep ops r₀ N pA fj fm Y₁ Y₂ s)) ∧
      ∀ Rf, (vacBeyondStep ops r₀ N pA fj fm Y₁ Y₂ s).Extends Rf → Record.DiscHyps Cat dimE K wk m leg Rf →
        DF Rf s → FDF Rf s fm → Banked bank s → fm.Banked bank →
        DF Rf (vacBeyondStep ops r₀ N pA fj fm Y₁ Y₂ s) ∧
          DCrit Cat K leg Rf s (vacBeyondStep ops r₀ N pA fj fm Y₁ Y₂ s) := by
  set x₁ := vacRotStep ops r₀ Y₁ (s, fm) with hx₁
  set x₂ := vacJuxtStep ops N pA x₁ with hx₂
  set rf := vacRotStep ops r₀ Y₂ x₂ with hrf
  have hB' : vacBeyondStep ops r₀ N pA fj fm Y₁ Y₂ s = (rf.1.vacSetContent fj rf.2.node).vacSetForm fm.node rf.2 := rfl
  have hE : rf.1.Extends (vacBeyondStep ops r₀ N pA fj fm Y₁ Y₂ s) := ⟨⟨[], by rw [hB']; simp [Record.vacSetForm,
    Record.vacSetContent]⟩, ⟨[], by rw [hB']; simp [Record.vacSetForm, Record.vacSetContent]⟩⟩
  have e₁ : s.Extends x₁.1 := vacRotStep_ext ops r₀ Y₁ (s, fm)
  have e₂ : x₁.1.Extends x₂.1 := vacJuxtStep_ext ops N pA x₁
  have e₃ : x₂.1.Extends rf.1 := vacRotStep_ext ops r₀ Y₂ x₂
  have hon₃ : Record.WordsOn letters rf.1 := hon.of_extends hE
  have hon₁ : Record.WordsOn letters x₁.1 := hon₃.of_extends (extends_trans e₂ e₃)
  have g : Record.PDGrow Cat dimE K wk m leg bank (s, fm) rf :=
    ((pDGrow_vacRotStep ops hRW r₀ Y₁ (s, fm) hr₀ (fun it hit => hY it (List.mem_append_left _ hit)) hon₁).trans
      (pDGrow_vacJuxtStep ops N pA x₁ hN)).trans
      (pDGrow_vacRotStep ops hRW r₀ Y₂ x₂ (extends_trans hr₀ (extends_trans e₁ e₂))
        (fun it hit => hY it (List.mem_append_right _ hit)) hon₃)
  refine ⟨extends_trans g.ext hE, fun hb hf g' hg => ?_, fun Rf hR hH hF hG hb hf => ?_⟩
  · rw [hB'] at hg
    simp only [Record.vacSetForm, Record.vacSetContent, List.mem_map] at hg
    obtain ⟨h, hh, rfl⟩ := hg
    split_ifs
    · exact (g.banked hb hf).2
    · exact (g.banked hb hf).1 h hh
  · obtain ⟨hF', hG', hc⟩ := g.step hb hf Rf (extends_trans hE hR) hH hF hG
    refine ⟨⟨fun g' hg => ?_, fun f hf' => ?_, hF.zero⟩, fun j hj1 hj2 => hc j hj1 (by rw [hB'] at hj2; exact hj2)⟩
    · rw [hB'] at hg
      simp only [Record.vacSetForm, Record.vacSetContent, List.mem_map] at hg
      obtain ⟨h, hh, rfl⟩ := hg
      split_ifs
      · exact ⟨by rw [hB']; exact hG'.1, hG'.2.1⟩
      · exact ⟨by rw [hB']; exact (hF'.maps h hh).1, (hF'.maps h hh).2⟩
    · rw [hB'] at hf'
      have hf'' : f ∈ (rf.1.vacSetContent fj rf.2.node).faces := hf'
      rcases mem_modify_or _ rf.1.faces fj f hf'' with h | ⟨y, -, rfl⟩
      · exact hF'.faces f h
      · exact hG'.2.2

/-! ## The disk -/

/-- **The emitted vector of the disk grows the record**, when the form of the disk is a stored form. -/
theorem dGrow_vacDiskStep (uTag pA fi : ℕ) (fm : BVForm) (s : Record) (hfm : fm ∈ s.forms) :
    Record.DGrow Cat dimE K wk m leg bank s (vacDiskStep ops uTag pA fi fm s) := by
  obtain ⟨fn, fR, fL, fmap⟩ := fm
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
    have hfa : (vacDiskStep ops uTag pA fi ⟨fn, none, fL, fmap⟩ s).faces =
        s.faces.modify fi (fun f => (f.1, f.2.1, n + 5)) := by
      simp [vacDiskStep, Record.vacSetForm, Record.vacSetContent, Record.vacPushWords, Record.pushExprs_faces,
        vacDiskNode, n]
    have hl : (vacDiskStep ops uTag pA fi ⟨fn, none, fL, fmap⟩ s).exprs.length = n + 6 := by rw [hn]; simp [n]
    refine ⟨⟨⟨_, hp⟩, ⟨_, hn⟩⟩, fun hb g hg => ?_, fun hb Rf hR hH hF => ?_⟩
    · rw [hf] at hg
      obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hg
      split_ifs
      · exact banked_none bank _ _
      · exact hb h hh
    have a0 := at_new hn hR (i := 0) (by simp)
    have a1 := at_new hn hR (i := 1) (by simp)
    have a2 := at_new hn hR (i := 2) (by simp)
    have a3 := at_new hn hR (i := 3) (by simp)
    have a4 := at_new hn hR (i := 4) (by simp)
    have a5 := at_new hn hR (i := 5) (by simp)
    simp only [List.getElem_cons_succ, List.getElem_cons_zero, Nat.add_zero] at a0 a1 a2 a3 a4 a5
    obtain ⟨hml, hmn⟩ := hF.maps _ hfm
    refine ⟨⟨fun g hg => ?_, fun f hf' => ?_, hF.zero⟩, ?_⟩
    · rw [hf] at hg
      obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hg
      split_ifs
      · exact ⟨by rw [hl]; show n + 3 < n + 6; omega, not_loose_of_kind a3 trivial⟩
      · exact hF.old (by rw [hl]; omega) hh
    · rw [hfa] at hf'
      rcases mem_modify_or _ s.faces fi f hf' with h | ⟨y, -, rfl⟩
      · exact hF.faces f h
      · exact not_loose_of_kind a5 trivial
    · intro j hj1 hj2 hlt e he hce
      change n ≤ j at hj1
      rw [hl] at hj2
      have : j = n ∨ j = n + 1 ∨ j = n + 2 ∨ j = n + 3 ∨ j = n + 4 ∨ j = n + 5 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [a0, Option.some.injEq] at he; subst he; exact absurd hce (by simp [ENode.DiscCritical])
      · rw [a1, Option.some.injEq] at he; subst he; exact absurd hce (by simp [ENode.DiscCritical])
      · rw [a2, Option.some.injEq] at he; subst he; exact absurd hce (by simp [ENode.DiscCritical])
      · have hBf : Record.Bodied Cat leg K Rf fmap :=
          bodied_of_nodeDisc (hlt fmap (by dsimp only at hml; omega)) hmn
        exact nodeDisc_mcomp a3 (by omega) (by omega) (portPos_cup a0).1
          (bodied_mtensor a2 (by dsimp only at hml; omega) (by omega) hBf (portId_ident a1).2)
      · rw [a4, Option.some.injEq] at he; subst he; exact absurd hce (by simp [ENode.DiscCritical])
      · exact nodeDisc_apply a5 (by omega) (by omega) (portPos_fixed hH.covered a4).1
          (bodied_of_nodeDisc (hlt (n + 3) (by omega)) (not_loose_of_kind a3 trivial))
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
    have hfa : (vacDiskStep ops uTag pA fi ⟨fn, some b, fL, fmap⟩ s).faces =
        s.faces.modify fi (fun f => (f.1, f.2.1, n + 7)) := by
      simp [vacDiskStep, Record.vacSetForm, Record.vacSetContent, Record.vacPushWords, Record.pushExprs_faces,
        vacDiskNode, n]
    have hl : (vacDiskStep ops uTag pA fi ⟨fn, some b, fL, fmap⟩ s).exprs.length = n + 8 := by rw [hn]; simp [n]
    refine ⟨⟨⟨_, hp⟩, ⟨_, hn⟩⟩, fun hb g hg => ?_, fun hb Rf hR hH hF => ?_⟩
    · rw [hf] at hg
      obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hg
      split_ifs
      · exact ⟨(hb _ hfm).1, fun w hw => by simp at hw⟩
      · exact hb h hh
    have a0 := at_new hn hR (i := 0) (by simp)
    have a1 := at_new hn hR (i := 1) (by simp)
    have a2 := at_new hn hR (i := 2) (by simp)
    have a3 := at_new hn hR (i := 3) (by simp)
    have a4 := at_new hn hR (i := 4) (by simp)
    have a5 := at_new hn hR (i := 5) (by simp)
    have a6 := at_new hn hR (i := 6) (by simp)
    have a7 := at_new hn hR (i := 7) (by simp)
    simp only [List.getElem_cons_succ, List.getElem_cons_zero, Nat.add_zero] at a0 a1 a2 a3 a4 a5 a6 a7
    obtain ⟨hml, hmn⟩ := hF.maps _ hfm
    refine ⟨⟨fun g hg => ?_, fun f hf' => ?_, hF.zero⟩, ?_⟩
    · rw [hf] at hg
      obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hg
      split_ifs
      · exact ⟨by rw [hl]; show n + 5 < n + 8; omega, not_loose_of_kind a5 trivial⟩
      · exact hF.old (by rw [hl]; omega) hh
    · rw [hfa] at hf'
      rcases mem_modify_or _ s.faces fi f hf' with h | ⟨y, -, rfl⟩
      · exact hF.faces f h
      · exact not_loose_of_kind a7 trivial
    · intro j hj1 hj2 hlt e he hce
      change n ≤ j at hj1
      rw [hl] at hj2
      have : j = n ∨ j = n + 1 ∨ j = n + 2 ∨ j = n + 3 ∨ j = n + 4 ∨ j = n + 5 ∨ j = n + 6 ∨ j = n + 7 := by
        omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [a0, Option.some.injEq] at he; subst he; exact absurd hce (by simp [ENode.DiscCritical])
      · rw [a1, Option.some.injEq] at he; subst he; exact absurd hce (by simp [ENode.DiscCritical])
      · rw [a2, Option.some.injEq] at he; subst he; exact absurd hce (by simp [ENode.DiscCritical])
      · rw [a3, Option.some.injEq] at he; subst he; exact absurd hce (by simp [ENode.DiscCritical])
      · rw [a4, Option.some.injEq] at he; subst he; exact absurd hce (by simp [ENode.DiscCritical])
      · have hBf : Record.Bodied Cat leg K Rf fmap :=
          bodied_of_nodeDisc (hlt fmap (by dsimp only at hml; omega)) hmn
        obtain ⟨la, hla, hpa⟩ := (portPos_fixedMap hH.covered a0).1
        obtain ⟨lb, hlb, -⟩ := (portPos_cup a1).1
        exact nodeDisc_mcomp a5 (by omega) (by omega) (portPos_mtensor a2 (by omega) (by omega) hla hlb (Or.inl hpa))
          (bodied_mtensor a4 (by dsimp only at hml; omega) (by omega) hBf (portId_ident a3).2)
      · rw [a6, Option.some.injEq] at he; subst he; exact absurd hce (by simp [ENode.DiscCritical])
      · exact nodeDisc_apply a7 (by omega) (by omega) (portPos_fixed hH.covered a6).1
          (bodied_of_nodeDisc (hlt (n + 5) (by omega)) (not_loose_of_kind a5 trivial))

/-! ## The vacuum step -/

theorem vacInsert_content (r : Record) (i κ p : ℕ) (f : List ℕ × List (List RItem) × ℕ) :
    (vacInsert r i κ p f).2.2 = f.2.2 := by
  unfold vacInsert; dsimp only; split_ifs <;> rfl

theorem dGrow_vacTrees (r : Record) (i : ℕ) (M : Letter) :
    Record.DGrow Cat dimE K wk m leg bank r (r.vacTrees i M) := by
  refine dGrow_of_contents ⟨_, vacTrees_program r i M⟩ (vacTrees_exprs r i M) (vacTrees_forms r i M) fun f hf => ?_
  rcases hc : r.vacCross i with _ | ⟨κ, p, b⟩
  · simp only [Record.vacTrees, hc, List.mem_map] at hf
    obtain ⟨g, hg, rfl⟩ := hf
    exact ⟨g, hg, (vacInsert_content _ _ _ _ _).symm⟩
  · simp only [Record.vacTrees, hc, List.mem_map] at hf
    obtain ⟨g, hg, rfl⟩ := hf
    exact ⟨g, hg, rfl⟩

/-- **The vacuum step grows the record**, from a record whose stored forms are banked, when the items of the face
beyond name nodes of the program, the words of the program after it are on the listed letters, and the sides of the
rotations are read. -/
theorem dGrow_vacFull (hRW : RotReadSpecW Cat dimE wk m leg ops) {r : Record} (i : ℕ) (hBr : Banked bank r)
    (hY : ∀ fm N, r.formOfNode (r.faces.getD (r.vacFaceIdx i) ([], [], 0)).2.2 = some fm → fm.left = some N →
      ∀ it ∈ (r.vacSplit i (K.wire N)).1 ++ (r.vacSplit i (K.wire N)).2, it.node < r.program.length)
    (hon : Record.WordsOn letters (r.vacFull ops i)) :
    Record.DGrow Cat dimE K wk m leg bank r (r.vacFull ops i) := by
  unfold Record.vacFull
  unfold Record.vacFull at hon
  dsimp only at hon ⊢
  split
  · exact Record.DGrow.refl r
  next fm hfm =>
  rw [hfm] at hon
  dsimp only at hon
  obtain ⟨hm₁, -⟩ := Record.formOfNode_mem_node hfm
  split
  · exact Record.DGrow.refl r
  next N hL =>
  rw [hL] at hon
  dsimp only at hon
  have hN : bank false N := (hBr fm hm₁).2 N hL
  have g₁ : Record.DGrow Cat dimE K wk m leg bank r (r.vacTrees i (K.wire N)) := dGrow_vacTrees r i (K.wire N)
  have gD := dGrow_vacDiskStep (Cat := Cat) (dimE := dimE) (wk := wk) (m := m) (leg := leg) ops ops.unitTag
    r.program.length (r.vacFaceIdx i) fm (r.vacTrees i (K.wire N)) (by rw [vacTrees_forms]; exact hm₁)
  have g₂ := g₁.trans gD
  split
  · exact g₂
  next fm₂ hfm₂ =>
  rw [hfm₂] at hon
  dsimp only at hon
  obtain ⟨hm₂, hn₂⟩ := Record.formOfNode_mem_node hfm₂
  set r₂ := vacDiskStep ops ops.unitTag r.program.length (r.vacFaceIdx i) fm (r.vacTrees i (K.wire N))
  obtain ⟨hx₃, hb₃, hs₃⟩ := vacBeyond_step ops hRW r N r.program.length (r.vacFaceIdx (r.graph.vacKb i)) fm₂
    (r.vacSplit i (K.wire N)).1 (r.vacSplit i (K.wire N)).2 r₂ g₂.ext (hY fm N hfm hL) hN hon
  refine ⟨extends_trans g₂.ext hx₃, fun hb => hb₃ (g₂.banked hb) (hb fm₂ hm₂), fun hb Rf hR hH hF => ?_⟩
  obtain ⟨hF₂, hc₂⟩ := g₂.step hb Rf (extends_trans hx₃ hR) hH hF
  have hG : FDF Rf r₂ fm₂ := ⟨lt_of_lt_of_le (hF.maps fm₂ hm₂).1 g₂.ext.length_le, (hF.maps fm₂ hm₂).2,
    by rw [hn₂]; exact hF.content (r.vacFaceIdx (r.graph.vacKb i))⟩
  obtain ⟨hF₃, hc₃⟩ := hs₃ Rf hR hH hF₂ hG (g₂.banked hb) (hb fm₂ hm₂)
  exact ⟨hF₃, dCrit_trans_wb hc₂ hc₃⟩

end Rot

end SymPlGH.Paper.Section14Composite
