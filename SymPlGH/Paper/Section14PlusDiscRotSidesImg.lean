module

public import SymPlGH.Paper.Section14PlusDiscTSide
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveSteps
public import SymPlGH.Paper.Section14RecordPlusRunsChainSpansFacts

/-!
# Parts of an expansion without occurrences matched through images of their letters (Section 14.10, Lemma 14.47)

A part `s` of the text `cT` without occurrences moves no letter at its bands (`compMoves_one_of_occFree`). When its
letters are given images `img` such that the two letters of every band and of every crossing or reader step at its
leaves have the same image (`PieceImg`, which also records the images read along its source and its target), and the
letter map agrees with `img` on its letters, its steps are matched in any text by chains without steps
(`TSideSim.ofPieceImg`). `PieceImg` passes to composites whose target images are the source images of the second arm
(`PieceImg.comp`) and to tensor products (`PieceImg.tensor`), and holds at identities, cups, caps, tables whose passing
letters keep their images, and readers whose two letters share their image.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## No move at the bands of a part without occurrences -/

section Moves

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms)
  (inProgram outP : CExpr R₀.signature → H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)

/-- **The bands of a part without occurrences carry no move.** -/
theorem compMoves_one_of_occFree (hact : ∀ t, act t 1 = 1) :
    ∀ (s : CExpr R₀.signature), OccFree s = true → ∀ (ρ : H) (vb : ℕ) (y : List (Fin d)) (i k : ℕ),
      movesPerm (((compMoves T code act inProgram outP X ws ρ s vb y).getD i fun _ => []) k) = 1
  | .comp f g, h, ρ, vb, y, i, k => by
      simp only [OccFree, Bool.and_eq_true] at h
      rw [compMoves]
      cases i with
      | zero =>
          rw [List.getD_cons_zero]
          exact movesPerm_srcMoves_occFree T code act inProgram outP X ws hact g h.2 _ _ _ _
      | succ i =>
          rw [List.getD_cons_succ]
          by_cases hi : i < (compMoves T code act inProgram outP X ws ρ f vb y).length
          · rw [List.getD_append _ _ _ _ hi]
            exact compMoves_one_of_occFree hact f h.1 ρ vb y i k
          · rw [List.getD_append_right _ _ _ _ (by omega)]
            exact compMoves_one_of_occFree hact g h.2 ρ _ y _ k
  | .tensor f g, h, ρ, vb, y, i, k => by
      simp only [OccFree, Bool.and_eq_true] at h
      rw [compMoves]
      by_cases hi : i < (compMoves T code act inProgram outP X ws (permLift (outP g) ρ) f vb y).length
      · rw [List.getD_append _ _ _ _ hi]
        exact compMoves_one_of_occFree hact f h.1 _ vb y i k
      · rw [List.getD_append_right _ _ _ _ (by omega)]
        exact compMoves_one_of_occFree hact g h.2 ρ _ y _ k
  | .occ _, h, _, _, _, _, _ => by simp [OccFree] at h
  | .read _, _, _, _, _, i, k => by simp [compMoves, movesPerm]
  | .select _, _, _, _, _, i, k => by simp [compMoves, movesPerm]
  | .identity _, _, _, _, _, i, k => by simp [compMoves, movesPerm]
  | .cup _, _, _, _, _, i, k => by simp [compMoves, movesPerm]
  | .cap _, _, _, _, _, i, k => by simp [compMoves, movesPerm]
  | .table _ _ _, _, _, _, _, i, k => by simp [compMoves, movesPerm]

end Moves

/-! ## The leaf of a step -/

section StepLeaf

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} {ws : WordProgram}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {c s : CExpr R₀.signature} {o i vb : ℕ}

/-- **A crossing or reader step stays at one leaf.** -/
theorem stepJoins_fst {st : FlowStep} {x z : ℕ × ℕ} (hs : StepJoins ws passes c st x z)
    (hnb : ∀ k j, st ≠ .band k j) : z.1 = x.1 := by
  cases st with
  | band k j => exact absurd rfl (hnb k j)
  | cross o' j =>
      obtain ⟨l, s', t, -, -, -, rfl, rfl⟩ := hs
      rfl
  | read o' =>
      obtain ⟨-, rfl, rfl⟩ := hs
      rfl

/-- **A crossing or reader step starting in a placed part** is a crossing at a table of the part or a reader step at a
reader or a selection of one letter of the part. -/
theorem stepJoins_at_leaf (hp : PosAt c s o i vb) {st : FlowStep} {x z : ℕ × ℕ}
    (hs : StepJoins ws passes c st x z) (hnb : ∀ k j, st ≠ .band k j) (hlo : o ≤ x.1)
    (hhi : x.1 < o + leafCount s) :
    z.1 = x.1 ∧
    ((∃ l s' t j, (x.1, CExpr.table l s' t) ∈ leavesFrom s o ∧ j < (portWordAt ws t).length ∧ passes l s' t j ∧
        x.2 = tableCont ws s' (portWordAt ws s').length j ∧ z.2 = (portWordAt ws s').length + j) ∨
      (((∃ a, (x.1, CExpr.read a) ∈ leavesFrom s o) ∨ (∃ a, (x.1, CExpr.select [a]) ∈ leavesFrom s o)) ∧
        x.2 = 1 ∧ z.2 = 0)) := by
  refine ⟨stepJoins_fst hs hnb, ?_⟩
  cases st with
  | band k j => exact absurd rfl (hnb k j)
  | cross o' j =>
      obtain ⟨l, s', t, h, hj, hpass, rfl, rfl⟩ := hs
      exact Or.inl ⟨l, s', t, j, hp.leaf_of_range h hlo hhi, hj, hpass, rfl, rfl⟩
  | read o' =>
      obtain ⟨⟨a, h⟩, rfl, rfl⟩ := hs
      refine Or.inr ⟨?_, rfl, rfl⟩
      rcases h with h | h
      · exact Or.inl ⟨a, hp.leaf_of_range h hlo hhi⟩
      · exact Or.inr ⟨a, hp.leaf_of_range (freeSelects_sub c 0 _ h) hlo hhi⟩

theorem PosAt.of_eq {c s : CExpr R₀.signature} {o o' i vb : ℕ} (h : PosAt c s o i vb) (e : o = o') :
    PosAt c s o' i vb := e ▸ h

end StepLeaf

/-! ## Parts with images of their letters -/

section Img

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} (ws : WordProgram)
  (passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop) (cT : CExpr R₀.signature) (img : ℕ × ℕ → ℕ × ℕ)

/-- **A part of `cT` whose letters have images `img`** agreeing along its bands and its leaf steps, with the images
`si`, `ti` read along its source and its target. -/
structure PieceImg (s : CExpr R₀.signature) (o : ℕ) (si ti : List (ℕ × ℕ)) : Prop where
  src : (runSrc ws s o).map (fun x => img x.1) = si
  tgt : (runTgt ws s o).map (fun x => img x.1) = ti
  bands : ∀ (i : ℕ) (A B : List (ℕ × ℕ)) (k : ℕ) (a b : ℕ × ℕ), (compPairs ws s o)[i]? = some (A, B) →
    A[k]? = some a → B[k]? = some b → img a = img b
  leaves : ∀ (st : FlowStep) (x z : ℕ × ℕ), StepJoins ws passes cT st x z → (∀ i k, st ≠ .band i k) →
    o ≤ x.1 → x.1 < o + leafCount s → img x = img z

variable {ws passes cT img}

theorem getElem?_img_of_map {l : List ((ℕ × ℕ) × Bool)} {w : List (ℕ × ℕ)} (h : l.map (fun x => img x.1) = w)
    {k : ℕ} {a : ℕ × ℕ} (ha : (l.map Prod.fst)[k]? = some a) : w[k]? = some (img a) := by
  subst h
  rw [List.getElem?_map] at ha ⊢
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp ha
  rw [hx]
  rfl

/-- **A composite**, the target images of the first arm being the source images of the second. -/
theorem PieceImg.comp {f g : CExpr R₀.signature} {o : ℕ} {sf tf tg : List (ℕ × ℕ)}
    (hf : PieceImg ws passes cT img f o sf tf) (hg : PieceImg ws passes cT img g (o + leafCount f) tf tg) :
    PieceImg ws passes cT img (.comp f g) o sf tg where
  src := hf.src
  tgt := hg.tgt
  bands i A B k a b hi ha hb := by
    cases i with
    | zero =>
        simp only [compPairs, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hi
        obtain ⟨rfl, rfl⟩ := hi
        have h1 := getElem?_img_of_map hf.tgt ha
        have h2 := getElem?_img_of_map hg.src hb
        rw [h1] at h2
        exact Option.some.inj h2
    | succ i =>
        rw [compPairs, List.getElem?_cons_succ] at hi
        by_cases h : i < (compPairs ws f o).length
        · rw [List.getElem?_append_left h] at hi
          exact hf.bands i A B k a b hi ha hb
        · rw [List.getElem?_append_right (by omega)] at hi
          exact hg.bands _ A B k a b hi ha hb
  leaves st x z hs hn hlo hhi := by
    by_cases h : x.1 < o + leafCount f
    · exact hf.leaves st x z hs hn hlo h
    · exact hg.leaves st x z hs hn (by omega) (by simp only [leafCount] at hhi; omega)

/-- **A tensor product.** -/
theorem PieceImg.tensor {f g : CExpr R₀.signature} {o : ℕ} {sf tf sg tg : List (ℕ × ℕ)}
    (hf : PieceImg ws passes cT img f o sf tf) (hg : PieceImg ws passes cT img g (o + leafCount f) sg tg) :
    PieceImg ws passes cT img (.tensor f g) o (sf ++ sg) (tf ++ tg) where
  src := by rw [runSrc, List.map_append, hf.src, hg.src]
  tgt := by rw [runTgt, List.map_append, hf.tgt, hg.tgt]
  bands i A B k a b hi ha hb := by
    rw [compPairs] at hi
    by_cases h : i < (compPairs ws f o).length
    · rw [List.getElem?_append_left h] at hi
      exact hf.bands i A B k a b hi ha hb
    · rw [List.getElem?_append_right (by omega)] at hi
      exact hg.bands _ A B k a b hi ha hb
  leaves st x z hs hn hlo hhi := by
    by_cases h : x.1 < o + leafCount f
    · exact hf.leaves st x z hs hn hlo h
    · exact hg.leaves st x z hs hn (by omega) (by simp only [leafCount] at hhi; omega)

/-- **A composite** whose second arm is given at a leaf equal to the leaf after the first. -/
theorem PieceImg.comp_at {f g : CExpr R₀.signature} {o o' : ℕ} {sf tf tg : List (ℕ × ℕ)}
    (hf : PieceImg ws passes cT img f o sf tf) (hg : PieceImg ws passes cT img g o' tf tg)
    (ho : o' = o + leafCount f) : PieceImg ws passes cT img (.comp f g) o sf tg := by
  subst ho; exact hf.comp hg

/-- **A tensor product** whose second arm is given at a leaf equal to the leaf after the first. -/
theorem PieceImg.tensor_at {f g : CExpr R₀.signature} {o o' : ℕ} {sf tf sg tg : List (ℕ × ℕ)}
    (hf : PieceImg ws passes cT img f o sf tf) (hg : PieceImg ws passes cT img g o' sg tg)
    (ho : o' = o + leafCount f) : PieceImg ws passes cT img (.tensor f g) o (sf ++ sg) (tf ++ tg) := by
  subst ho; exact hf.tensor hg

/-- The same part with its images rewritten. -/
theorem PieceImg.congr {s : CExpr R₀.signature} {o : ℕ} {si ti si' ti' : List (ℕ × ℕ)}
    (h : PieceImg ws passes cT img s o si ti) (hs : si = si') (ht : ti = ti') :
    PieceImg ws passes cT img s o si' ti' := hs ▸ ht ▸ h

/-- **A leaf without crossings and readers**: an identity, a cup or a cap placed in `cT`. -/
theorem PieceImg.plain {s : CExpr R₀.signature} {o i vb : ℕ} (hp : PosAt cT s o i vb)
    (hleaf : leavesFrom s o = [(o, s)]) (hc : compPairs ws s o = [])
    (hs : ∀ l s' t, s ≠ .table l s' t) (hr : ∀ a, s ≠ .read a) (hse : ∀ a, s ≠ .select [a]) :
    PieceImg ws passes cT img s o ((runSrc ws s o).map fun x => img x.1) ((runTgt ws s o).map fun x => img x.1) where
  src := rfl
  tgt := rfl
  bands i A B k a b hi := by rw [hc] at hi; simp at hi
  leaves st x z hst hn hlo hhi := by
    obtain ⟨-, h⟩ := stepJoins_at_leaf hp hst hn hlo hhi
    rw [hleaf] at h
    rcases h with ⟨l, s', t, j, h, -⟩ | ⟨⟨a, h⟩ | ⟨a, h⟩, -⟩ <;>
      simp only [List.mem_singleton, Prod.mk.injEq] at h
    · exact absurd h.2.symm (hs l s' t)
    · exact absurd h.2.symm (hr a)
    · exact absurd h.2.symm (hse a)

theorem PieceImg.identity {w : ℕ × Bool} {o i vb : ℕ} (hp : PosAt cT (.identity w) o i vb) :
    PieceImg ws passes cT img (.identity w) o ((List.range (portWordAt ws w).length).map fun u => img (o, u))
      ((List.range (portWordAt ws w).length).map fun u => img (o, u)) :=
  (PieceImg.plain hp rfl rfl (by intros; simp) (by intros; simp) (by intros; simp)).congr
    (by simp [runSrc, lettersAt, Function.comp_def]) (by simp [runTgt, lettersAt, Function.comp_def])

theorem PieceImg.cup {w : ℕ × Bool} {o i vb : ℕ} (hp : PosAt cT (.cup w) o i vb) :
    PieceImg ws passes cT img (.cup w) o []
      ((List.range (portWordAt ws w).length).map (fun u => img (o, u)) ++
        ((List.range (portWordAt ws w).length).map fun u => img (o, u)).reverse) :=
  (PieceImg.plain hp rfl rfl (by intros; simp) (by intros; simp) (by intros; simp)).congr
    (by simp [runSrc]) (by simp [runTgt, lettersAt, List.map_reverse, Function.comp_def])

theorem PieceImg.cap {w : ℕ × Bool} {o i vb : ℕ} (hp : PosAt cT (.cap w) o i vb) :
    PieceImg ws passes cT img (.cap w) o
      (((List.range (portWordAt ws w).length).map fun u => img (o, u)).reverse ++
        (List.range (portWordAt ws w).length).map (fun u => img (o, u))) [] :=
  (PieceImg.plain hp rfl rfl (by intros; simp) (by intros; simp) (by intros; simp)).congr
    (by simp [runSrc, lettersAt, List.map_reverse, Function.comp_def]) (by simp [runTgt])

/-- **A table whose passing letters keep their images.** -/
theorem PieceImg.table {l : ℕ} {s t : ℕ × Bool} {o i vb : ℕ} (hp : PosAt cT (.table l s t) o i vb)
    (hcross : ∀ j, passes l s t j → j < (portWordAt ws t).length →
      img (o, tableCont ws s (portWordAt ws s).length j) = img (o, (portWordAt ws s).length + j)) :
    PieceImg ws passes cT img (.table l s t) o ((List.range (portWordAt ws s).length).map fun u => img (o, u))
      ((List.range (portWordAt ws t).length).map fun j => img (o, (portWordAt ws s).length + j)) where
  src := by simp [runSrc, lettersAt, Function.comp_def]
  tgt := by simp [runTgt, Function.comp_def]
  bands i A B k a b hi := by simp [compPairs] at hi
  leaves st x z hst hn hlo hhi := by
    obtain ⟨hz, h⟩ := stepJoins_at_leaf hp hst hn hlo hhi
    have hx : x.1 = o := by simp only [leafCount] at hhi; omega
    rcases h with ⟨l', s', t', j, h, hj, hpass, h1, h2⟩ | ⟨⟨a, h⟩ | ⟨a, h⟩, -⟩ <;>
      simp only [leavesFrom, List.mem_singleton, Prod.mk.injEq, CExpr.table.injEq, reduceCtorEq, and_false] at h
    obtain ⟨-, hl2, hs2, ht2⟩ := h
    subst l' s' t'
    have e1 : x = (o, tableCont ws s (portWordAt ws s).length j) := Prod.ext hx h1
    have e2 : z = (o, (portWordAt ws s).length + j) := Prod.ext (hz.trans hx) h2
    rw [e1, e2]
    exact hcross j hpass hj

/-- **A reader whose two letters share their image.** -/
theorem PieceImg.read {a : Fin R₀.letters} {o i vb : ℕ} (hp : PosAt cT (.read a) o i vb)
    (h : img (o, 1) = img (o, 0)) :
    PieceImg ws passes cT img (.read a) o [img (o, 0)] [img (o, 1)] where
  src := by simp [runSrc, lettersAt, Function.comp_def]
  tgt := by simp [runTgt, Function.comp_def]
  bands i A B k a b hi := by simp [compPairs] at hi
  leaves st x z hst hn hlo hhi := by
    obtain ⟨hz, hh⟩ := stepJoins_at_leaf hp hst hn hlo hhi
    have hx : x.1 = o := by simp only [leafCount] at hhi; omega
    rcases hh with ⟨l', s', t', j, h', -⟩ | ⟨-, h1, h2⟩
    · simp [leavesFrom] at h'
    · have e1 : x = (o, 1) := Prod.ext hx h1
      have e2 : z = (o, 0) := Prod.ext (hz.trans hx) h2
      rw [e1, e2]
      exact h

end Img

/-! ## The steps of a part matched from the images -/

section Sim

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {inProgram outP : CExpr R₀.signature → H} {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {lm : ℕ × ℕ → ℕ × ℕ} {U : ℕ × ℕ → Prop}
  {cT cD : CExpr R₀.signature} {yT yD : List (Fin d)} {img : ℕ × ℕ → ℕ × ℕ}

/-- **The steps of a part without occurrences are matched** where the letter map agrees with images of its letters
that agree along its bands and leaf steps. -/
theorem TSideSim.ofPieceImg (hact : ∀ t, act t 1 = 1) {s : CExpr R₀.signature} {o vb : ℕ} {l : H}
    {si ti : List (ℕ × ℕ)} (hf : OccFree s = true) (h : PieceImg ws passes cT img s o si ti)
    (hlm : ∀ x : ℕ × ℕ, o ≤ x.1 → x.1 < o + leafCount s → U x → lm x = img x) :
    TSideSim T code act inProgram outP X ws passes lm U cT cD yT yD s o vb l where
  bands i A B k a b hi ha hb hua hub := by
    rw [compMoves_one_of_occFree T code act inProgram outP X ws hact s hf]
    have hr := compPairs_range (ws := ws) s o (A, B) (List.mem_of_getElem? hi)
    have hra := hr a (List.mem_append_left _ (List.mem_of_getElem? ha))
    have hrb := hr b (List.mem_append_right _ (List.mem_of_getElem? hb))
    apply WireMove.of_eq
    rw [hlm a hra.1 hra.2 hua, hlm b hrb.1 hrb.2 hub, h.bands i A B k a b hi ha hb]
  leaves st x z hs hn hlo hhi hx hz := by
    have hz1 := stepJoins_fst hs hn
    apply WireMove.of_eq
    rw [hlm x hlo hhi hx, hlm z (by omega) (by omega) hz, h.leaves st x z hs hn hlo hhi]

end Sim

/-! ## The letters of a part -/

section Letters

variable {n : ℕ} {S : CouponSignature n} (ws : WordProgram)

/-- **The number of letters of a leaf**: those of its source and of its target, a cup, a cap and an identity having one
letter for each pair. -/
def pieceLets : CExpr S → ℕ
  | .identity w => (portWordAt ws w).length
  | .cup w => (portWordAt ws w).length
  | .cap w => (portWordAt ws w).length
  | .table _ s t => (portWordAt ws s).length + (portWordAt ws t).length
  | .read _ => 2
  | .select ls => 2 * ls.length
  | .occ k => (S.input k).length + (S.output k).length
  | _ => 0

/-- The number of letters of the leaf `ℓ` of a part at the leaf `o`. -/
def lettersOfLeaf (s : CExpr S) (o ℓ : ℕ) : ℕ :=
  (((leavesFrom s o).find? fun e => e.1 = ℓ).map fun e => pieceLets ws e.2).getD 0

/-- **A letter of a part**: at one of its leaves, below the number of letters of that leaf. -/
def IsLetterOf (s : CExpr S) (o : ℕ) (x : ℕ × ℕ) : Prop :=
  o ≤ x.1 ∧ x.1 < o + leafCount s ∧ x.2 < lettersOfLeaf ws s o x.1

variable {ws}

theorem find?_leaves_none {c : CExpr S} {o ℓ : ℕ} (h : ℓ < o ∨ o + leafCount c ≤ ℓ) :
    (leavesFrom c o).find? (fun e => e.1 = ℓ) = none := by
  rw [List.find?_eq_none]
  intro e he
  have := leavesFrom_fst_bounds c o he
  simp only [decide_eq_true_eq]
  omega

theorem lettersOfLeaf_split {f g : CExpr S} {o ℓ : ℕ} {L : List (ℕ × CExpr S)}
    (hl : leavesFrom f o ++ leavesFrom g (o + leafCount f) = L) :
    ((L.find? fun e => e.1 = ℓ).map fun e => pieceLets ws e.2).getD 0 =
      if ℓ < o + leafCount f then lettersOfLeaf ws f o ℓ else lettersOfLeaf ws g (o + leafCount f) ℓ := by
  subst hl
  rw [List.find?_append]
  split_ifs with h
  · rw [find?_leaves_none (c := g) (Or.inl h), Option.or_none]; rfl
  · rw [find?_leaves_none (c := f) (Or.inr (by omega)), Option.none_or]; rfl

theorem lettersOfLeaf_comp {f g : CExpr S} {o ℓ : ℕ} :
    lettersOfLeaf ws (.comp f g) o ℓ =
      if ℓ < o + leafCount f then lettersOfLeaf ws f o ℓ else lettersOfLeaf ws g (o + leafCount f) ℓ :=
  lettersOfLeaf_split rfl

theorem lettersOfLeaf_tensor {f g : CExpr S} {o ℓ : ℕ} :
    lettersOfLeaf ws (.tensor f g) o ℓ =
      if ℓ < o + leafCount f then lettersOfLeaf ws f o ℓ else lettersOfLeaf ws g (o + leafCount f) ℓ :=
  lettersOfLeaf_split rfl

theorem IsLetterOf.compL {f g : CExpr S} {o : ℕ} {x : ℕ × ℕ} (h : IsLetterOf ws f o x) :
    IsLetterOf ws (.comp f g) o x := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, by simp only [leafCount]; omega, ?_⟩
  rw [lettersOfLeaf_comp, if_pos h2]; exact h3

theorem IsLetterOf.compR {f g : CExpr S} {o : ℕ} {x : ℕ × ℕ} (h : IsLetterOf ws g (o + leafCount f) x) :
    IsLetterOf ws (.comp f g) o x := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by omega, by simp only [leafCount]; omega, ?_⟩
  rw [lettersOfLeaf_comp, if_neg (by omega)]; exact h3

theorem IsLetterOf.tensL {f g : CExpr S} {o : ℕ} {x : ℕ × ℕ} (h : IsLetterOf ws f o x) :
    IsLetterOf ws (.tensor f g) o x := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, by simp only [leafCount]; omega, ?_⟩
  rw [lettersOfLeaf_tensor, if_pos h2]; exact h3

theorem IsLetterOf.tensR {f g : CExpr S} {o : ℕ} {x : ℕ × ℕ} (h : IsLetterOf ws g (o + leafCount f) x) :
    IsLetterOf ws (.tensor f g) o x := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by omega, by simp only [leafCount]; omega, ?_⟩
  rw [lettersOfLeaf_tensor, if_neg (by omega)]; exact h3

theorem lettersOfLeaf_leaf {s : CExpr S} {o : ℕ} (hs : leavesFrom s o = [(o, s)]) :
    lettersOfLeaf ws s o o = pieceLets ws s := by
  simp [lettersOfLeaf, hs]

/-- **The letters read along the source of a part are letters of the part.** -/
theorem runSrc_isLetter : ∀ (s : CExpr S) (o : ℕ) (p : (ℕ × ℕ) × Bool), p ∈ runSrc ws s o → IsLetterOf ws s o p.1
  | .comp f g, o, p, h => (runSrc_isLetter f o p h).compL
  | .tensor f g, o, p, h => by
      rcases List.mem_append.mp h with h | h
      · exact (runSrc_isLetter f o p h).tensL
      · exact (runSrc_isLetter g _ p h).tensR
  | .identity w, o, p, h => by
      simp only [runSrc, lettersAt, List.mem_map, List.mem_range] at h
      obtain ⟨i, hi, rfl⟩ := h
      exact ⟨le_rfl, by simp [leafCount], by rw [lettersOfLeaf_leaf rfl]; exact hi⟩
  | .cup w, o, p, h => by simp [runSrc] at h
  | .cap w, o, p, h => by
      simp only [runSrc, lettersAt, List.mem_append, List.mem_reverse, List.mem_map, List.mem_range] at h
      rcases h with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ <;>
        exact ⟨le_rfl, by simp [leafCount], by rw [lettersOfLeaf_leaf rfl]; exact hi⟩
  | .table l s t, o, p, h => by
      simp only [runSrc, lettersAt, List.mem_map, List.mem_range] at h
      obtain ⟨i, hi, rfl⟩ := h
      exact ⟨le_rfl, by simp [leafCount], by rw [lettersOfLeaf_leaf rfl]; simp only [pieceLets]; omega⟩
  | .read a, o, p, h => by
      simp only [runSrc, lettersAt, List.mem_map, List.mem_range] at h
      obtain ⟨i, hi, rfl⟩ := h
      exact ⟨le_rfl, by simp [leafCount], by rw [lettersOfLeaf_leaf rfl]; simp only [pieceLets]; omega⟩
  | .select ls, o, p, h => by
      simp only [runSrc, lettersAt, List.mem_map, List.mem_range] at h
      obtain ⟨i, hi, rfl⟩ := h
      exact ⟨le_rfl, by simp [leafCount], by rw [lettersOfLeaf_leaf rfl]; simp only [pieceLets]; omega⟩
  | .occ k, o, p, h => by
      simp only [runSrc, lettersAt, List.mem_map, List.mem_range] at h
      obtain ⟨i, hi, rfl⟩ := h
      exact ⟨le_rfl, by simp [leafCount], by rw [lettersOfLeaf_leaf rfl]; simp only [pieceLets]; omega⟩

/-- **The letters read along the target of a part are letters of the part.** -/
theorem runTgt_isLetter : ∀ (s : CExpr S) (o : ℕ) (p : (ℕ × ℕ) × Bool), p ∈ runTgt ws s o → IsLetterOf ws s o p.1
  | .comp f g, o, p, h => (runTgt_isLetter g _ p h).compR
  | .tensor f g, o, p, h => by
      rcases List.mem_append.mp h with h | h
      · exact (runTgt_isLetter f o p h).tensL
      · exact (runTgt_isLetter g _ p h).tensR
  | .identity w, o, p, h => by
      simp only [runTgt, lettersAt, List.mem_map, List.mem_range] at h
      obtain ⟨i, hi, rfl⟩ := h
      exact ⟨le_rfl, by simp [leafCount], by rw [lettersOfLeaf_leaf rfl]; exact hi⟩
  | .cup w, o, p, h => by
      simp only [runTgt, lettersAt, List.mem_append, List.mem_reverse, List.mem_map, List.mem_range] at h
      rcases h with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ <;>
        exact ⟨le_rfl, by simp [leafCount], by rw [lettersOfLeaf_leaf rfl]; exact hi⟩
  | .cap w, o, p, h => by simp [runTgt] at h
  | .table l s t, o, p, h => by
      simp only [runTgt, List.mem_map, List.mem_range] at h
      obtain ⟨i, hi, rfl⟩ := h
      exact ⟨le_rfl, by simp [leafCount], by rw [lettersOfLeaf_leaf rfl]; simp only [pieceLets]; omega⟩
  | .read a, o, p, h => by
      simp only [runTgt, List.mem_singleton] at h
      subst h
      exact ⟨le_rfl, by simp [leafCount], by rw [lettersOfLeaf_leaf rfl]; simp only [pieceLets]; omega⟩
  | .select ls, o, p, h => by
      simp only [runTgt, List.mem_map, List.mem_range] at h
      obtain ⟨i, hi, rfl⟩ := h
      exact ⟨le_rfl, by simp [leafCount], by rw [lettersOfLeaf_leaf rfl]; simp only [pieceLets]; omega⟩
  | .occ k, o, p, h => by
      simp only [runTgt, List.mem_map, List.mem_range] at h
      obtain ⟨i, hi, rfl⟩ := h
      exact ⟨le_rfl, by simp [leafCount], by rw [lettersOfLeaf_leaf rfl]; simp only [pieceLets]; omega⟩

/-- **The letters of the bands of a part are letters of the part.** -/
theorem compPairs_isLetter : ∀ (s : CExpr S) (o : ℕ) (AB : List (ℕ × ℕ) × List (ℕ × ℕ)),
    AB ∈ compPairs ws s o → ∀ a ∈ AB.1 ++ AB.2, IsLetterOf ws s o a
  | .comp f g, o, AB, h, a, ha => by
      simp only [compPairs, List.mem_cons, List.mem_append] at h
      rcases h with rfl | h | h
      · rcases List.mem_append.mp ha with ha | ha
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
          exact (runTgt_isLetter f o p hp).compL
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
          exact (runSrc_isLetter g _ p hp).compR
      · exact (compPairs_isLetter f o AB h a ha).compL
      · exact (compPairs_isLetter g _ AB h a ha).compR
  | .tensor f g, o, AB, h, a, ha => by
      simp only [compPairs, List.mem_append] at h
      rcases h with h | h
      · exact (compPairs_isLetter f o AB h a ha).tensL
      · exact (compPairs_isLetter g _ AB h a ha).tensR
  | .identity _, _, _, h, _, _ | .cup _, _, _, h, _, _ | .cap _, _, _, h, _, _ | .table _ _ _, _, _, h, _, _
  | .read _, _, _, h, _, _ | .select _, _, _, h, _, _ | .occ _, _, _, h, _, _ => by simp [compPairs] at h

/-- The number of letters at a leaf of a part is that of the leaf. -/
theorem lettersOfLeaf_of_mem : ∀ (s : CExpr S) (o : ℕ) {e : ℕ × CExpr S}, e ∈ leavesFrom s o →
    lettersOfLeaf ws s o e.1 = pieceLets ws e.2
  | .comp f g, o, e, h => by
      rw [lettersOfLeaf_comp]
      rcases List.mem_append.mp h with h | h
      · have := leavesFrom_fst_bounds f o h
        rw [if_pos this.2]; exact lettersOfLeaf_of_mem f o h
      · have := leavesFrom_fst_bounds g _ h
        rw [if_neg (by omega)]; exact lettersOfLeaf_of_mem g _ h
  | .tensor f g, o, e, h => by
      rw [lettersOfLeaf_tensor]
      rcases List.mem_append.mp h with h | h
      · have := leavesFrom_fst_bounds f o h
        rw [if_pos this.2]; exact lettersOfLeaf_of_mem f o h
      · have := leavesFrom_fst_bounds g _ h
        rw [if_neg (by omega)]; exact lettersOfLeaf_of_mem g _ h
  | .identity _, _, _, h | .cup _, _, _, h | .cap _, _, _, h | .table _ _ _, _, _, h
  | .read _, _, _, h | .select _, _, _, h | .occ _, _, _, h => by
      simp only [leavesFrom, List.mem_singleton] at h; subst h; exact lettersOfLeaf_leaf rfl

end Letters

section StepLetters

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} {ws : WordProgram}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {c s : CExpr R₀.signature} {o i vb : ℕ}

/-- **The two letters of a crossing or reader step in a placed part are letters of the part**, where a table passes
only letters continuing their predecessor. -/
theorem stepJoins_isLetter (hp : PosAt c s o i vb)
    (hpass : ∀ l s' t j, passes l s' t j → 0 < j ∧ tableCont ws s' (portWordAt ws s').length j = j - 1)
    {st : FlowStep} {x z : ℕ × ℕ} (hs : StepJoins ws passes c st x z) (hnb : ∀ k j, st ≠ .band k j)
    (hlo : o ≤ x.1) (hhi : x.1 < o + leafCount s) : IsLetterOf ws s o x ∧ IsLetterOf ws s o z := by
  obtain ⟨hz, h⟩ := stepJoins_at_leaf hp hs hnb hlo hhi
  rcases h with ⟨l, s', t, j, he, hj, hps, h1, h2⟩ | ⟨⟨a, he⟩ | ⟨a, he⟩, h1, h2⟩
  · have hL := lettersOfLeaf_of_mem (ws := ws) s o he
    obtain ⟨_, hc⟩ := hpass l s' t j hps
    simp only [pieceLets] at hL
    refine ⟨⟨hlo, hhi, ?_⟩, ⟨by omega, by omega, ?_⟩⟩
    · rw [hL, h1, hc]; omega
    · rw [hz, hL, h2]; omega
  · have hL := lettersOfLeaf_of_mem (ws := ws) s o he
    simp only [pieceLets] at hL
    exact ⟨⟨hlo, hhi, by rw [hL, h1]; omega⟩, ⟨by omega, by omega, by rw [hz, hL, h2]; omega⟩⟩
  · have hL := lettersOfLeaf_of_mem (ws := ws) s o he
    simp only [pieceLets, List.length_singleton] at hL
    exact ⟨⟨hlo, hhi, by rw [hL, h1]; omega⟩, ⟨by omega, by omega, by rw [hz, hL, h2]; omega⟩⟩

end StepLetters

section SimL

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {inProgram outP : CExpr R₀.signature → H} {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {lm : ℕ × ℕ → ℕ × ℕ} {U : ℕ × ℕ → Prop}
  {cT cD : CExpr R₀.signature} {yT yD : List (Fin d)} {img : ℕ × ℕ → ℕ × ℕ}

/-- **The steps of a placed part without occurrences are matched** where the letter map agrees with images of its
letters that agree along its bands and leaf steps, the agreement asked at the letters of the part only. -/
theorem TSideSim.ofPieceImgL (hact : ∀ t, act t 1 = 1)
    (hpass : ∀ l s' t j, passes l s' t j → 0 < j ∧ tableCont ws s' (portWordAt ws s').length j = j - 1)
    {s : CExpr R₀.signature} {o i vb : ℕ} {l : H} {si ti : List (ℕ × ℕ)} (hp : PosAt cT s o i vb)
    (hf : OccFree s = true) (h : PieceImg ws passes cT img s o si ti)
    (hlm : ∀ x : ℕ × ℕ, IsLetterOf ws s o x → U x → lm x = img x) :
    TSideSim T code act inProgram outP X ws passes lm U cT cD yT yD s o vb l where
  bands i' A B k a b hi ha hb hua hub := by
    rw [compMoves_one_of_occFree T code act inProgram outP X ws hact s hf]
    have hr := compPairs_isLetter (ws := ws) s o (A, B) (List.mem_of_getElem? hi)
    apply WireMove.of_eq
    rw [hlm a (hr a (List.mem_append_left _ (List.mem_of_getElem? ha))) hua,
      hlm b (hr b (List.mem_append_right _ (List.mem_of_getElem? hb))) hub, h.bands i' A B k a b hi ha hb]
  leaves st x z hs hn hlo hhi hx hz := by
    obtain ⟨lx, lz⟩ := stepJoins_isLetter hp hpass hs hn hlo hhi
    apply WireMove.of_eq
    rw [hlm x lx hx, hlm z lz hz, h.leaves st x z hs hn hlo hhi]

end SimL

end SymPlGH.Paper.Section14Record
