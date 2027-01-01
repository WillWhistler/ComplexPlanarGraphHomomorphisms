module

public import SymPlGH.Paper.Section14PlusDetachedSubInv
public import SymPlGH.Paper.Section14PlusDetachedSimCopy
public import SymPlGH.Paper.Section14PlusDiscFamilyWrapAt
public import SymPlGH.Paper.Section14PlusDiscFamilyInnerE
public import SymPlGH.Paper.Section14PlusDiscLetterMapCover
public import SymPlGH.Paper.Section14PlusDetachedEqLam
public import SymPlGH.Paper.Section14PlusDiscFamilyRotPortWords
public import SymPlGH.Paper.Section14PlusDiscNodeWrapListed

/-!
# The readout without absorbed crossings in the disc of a detached tree (Section 14.10, Lemma 14.47)

A listed readout without absorbed crossings is, in the expansion, the readout with its legs `e`; in the disc of the
tree it is the construction (C1) whose local tensor is `e` with the loop passing its string and the cap of the dual
colour with the loop (`readCapPiece`), its front the string of the readout (`readDisc0`). Cups placed later in the
front split the legs of the string into windows between discs made of cups (`legPlace`, `CupDiscs`). The letters of
`e` go to the copy of `e` at the leaf `1` of the local tensor, and the letter `k` of the target of `e` is joined to the
letter of the front at the place of the leg `k`, through the crossing of the loop, the identity of the string beside
the cap, and the identities of the windows, with move `1` (`Record.detSubInv_readout0`).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

section Windows

variable {W A : Type} (K : Kinds W A)

/-- **The place in the front of a construction (C1) of the letter `k` of its legs**, the discs skipped. -/
def legPlace : Body W A → ℕ → ℕ
  | .nil, k => k
  | .disc d r, k => (d.front K).length + legPlace r k
  | .leg w r, k => if k < w.length then k else w.length + legPlace r (k - w.length)

/-- The number of the letters of the legs of a construction (C1). -/
def legLen : Body W A → ℕ
  | .nil => 0
  | .disc _ r => legLen r
  | .leg w r => w.length + legLen r

/-- **Every disc of a construction (C1) is made of cups.** -/
def CupDiscs : Body W A → Prop
  | .nil => True
  | .disc d r => CupImg K d ∧ CupDiscs r
  | .leg _ r => CupDiscs r

variable {K}

theorem legLen_insertCup : ∀ (b : Body W A) (n : ℕ) (X : List W), b.Placeable K n →
    legLen (b.insertCup K n X) = legLen b
  | .nil, n, X, _ => by simp [Body.insertCup, legLen]
  | .disc d r, n, X, hp => by
      rw [Body.insertCup]
      split_ifs with h
      · simp [legLen]
      · simp only [Body.Placeable] at hp
        have hr : r.Placeable K (n - (d.front K).length) := by
          rcases hp with hp | hp
          · exact absurd hp.1 h
          · exact hp.2
        simp [legLen, legLen_insertCup r _ X hr]
  | .leg w r, n, X, hp => by
      rw [Body.insertCup]
      split_ifs with h
      · simp only [legLen, List.length_take, List.length_drop]
        rcases h with h | h <;> omega
      · simp only [Body.Placeable] at hp
        have hr : r.Placeable K (n - w.length) := by
          rcases hp with hp | hp | hp
          · exact absurd (Or.inl hp) h
          · exact absurd (Or.inr hp) h
          · exact hp.2
        simp [legLen, legLen_insertCup r _ X hr]

theorem legPlace_insertCup : ∀ (b : Body W A) (n : ℕ) (X : List W), b.Placeable K n →
    ∀ k < legLen b, legPlace K (b.insertCup K n X) k = insShift n (2 * X.length) (legPlace K b k)
  | .nil, n, X, _, k, hk => by simp [legLen] at hk
  | .disc d r, n, X, hp, k, hk => by
      rw [Body.insertCup]
      simp only [Body.Placeable] at hp
      split_ifs with h
      · have hd : d.Placeable K n := by
          rcases hp with hp | hp
          · exact hp.2
          · omega
        rw [legPlace, legPlace, len_front_insertCup d n X hd h]
        unfold insShift
        split_ifs <;> omega
      · have hr : r.Placeable K (n - (d.front K).length) := by
          rcases hp with hp | hp
          · exact absurd hp.1 h
          · exact hp.2
        simp only [legPlace, legPlace_insertCup r _ X hr k hk]
        unfold insShift
        split_ifs <;> omega
  | .leg w r, n, X, hp, k, hk => by
      simp only [legLen] at hk
      rw [Body.insertCup]
      split_ifs with h
      · have hn : n ≤ w.length := by rcases h with h | h <;> omega
        simp only [legPlace, List.length_take, List.length_drop, Disc.front, List.length_append,
          len_dualStr, min_eq_left hn]
        unfold insShift
        split_ifs <;> (try rw [show k - n - (w.length - n) = k - w.length by omega]) <;> omega
      · simp only [Body.Placeable] at hp
        have hr : r.Placeable K (n - w.length) := by
          rcases hp with hp | hp | hp
          · exact absurd (Or.inl hp) h
          · exact absurd (Or.inr hp) h
          · exact hp.2
        have hn : w.length ≤ n := by
          by_contra hc
          exact h (Or.inl (by omega))
        simp only [legPlace]
        by_cases h2 : k < w.length
        · rw [if_pos h2, if_pos h2, insShift, if_pos (by omega)]
        · rw [if_neg h2, if_neg h2, legPlace_insertCup r _ X hr _ (by omega)]
          unfold insShift
          split_ifs <;> omega

theorem cupDiscs_insertCup : ∀ (b : Body W A) (n : ℕ) (X : List W), CupDiscs K b → b.Placeable K n →
    n ≤ (b.front K).length → (∀ w ∈ X, ¬ K.colour w) → CupDiscs K (b.insertCup K n X)
  | .nil, n, X, _, _, _, _ => by simp [Body.insertCup, CupDiscs, CupImg.bend]
  | .disc d r, n, X, hc, hp, hn, hX => by
      rw [Body.insertCup]
      simp only [Body.Placeable] at hp
      simp only [Body.front, List.length_append] at hn
      split_ifs with h
      · have hd : d.Placeable K n := by
          rcases hp with hp | hp
          · exact hp.2
          · omega
        exact ⟨hc.1.insertCup hd h hX, hc.2⟩
      · have hr : r.Placeable K (n - (d.front K).length) := by
          rcases hp with hp | hp
          · exact absurd hp.1 h
          · exact hp.2
        exact ⟨hc.1, cupDiscs_insertCup r _ X hc.2 hr (by omega) hX⟩
  | .leg w r, n, X, hc, hp, hn, hX => by
      rw [Body.insertCup]
      simp only [Body.front, List.length_append] at hn
      split_ifs with h
      · exact ⟨CupImg.bend X, hc⟩
      · simp only [Body.Placeable] at hp
        have hr : r.Placeable K (n - w.length) := by
          rcases hp with hp | hp | hp
          · exact absurd (Or.inl hp) h
          · exact absurd (Or.inr hp) h
          · exact hp.2
        have hn' : w.length ≤ n := by
          by_contra hc'
          exact h (Or.inl (by omega))
        exact cupDiscs_insertCup r _ X hc hr (by omega) hX

/-- **A string of legs with cups placed in its front**: the discs are made of cups, the legs keep their letters, and
the place of the letter `k` of the legs is `legPlace`. -/
theorem BodyInsAt.legs {w : List W} {B : Body W A} {τ : ℕ → ℕ} (h : BodyInsAt K (.leg w .nil) B τ) :
    CupDiscs K B ∧ legLen B = w.length ∧ ∀ k < w.length, τ k = legPlace K B k := by
  induction h with
  | refl =>
      refine ⟨trivial, by simp [legLen], fun k hk => ?_⟩
      simp [legPlace, hk]
  | cup n X _ hp hn hX ih =>
      obtain ⟨hc, hl, hs⟩ := ih
      refine ⟨cupDiscs_insertCup _ n X hc hp hn hX, by rw [legLen_insertCup _ n X hp, hl], fun k hk => ?_⟩
      rw [Function.comp_apply, hs k hk, legPlace_insertCup _ n X hp k (by omega)]

end Windows

section Inner

variable {W A : Type} {K : Kinds W A} {π : Type} {isDisc : π → Bool} {splitAt : ℕ → π → Option (π × π)}
  {cutAt : ℕ → ℕ → π → Option (π × π)}

/-- **A construction (C1) with a local tensor in its port, after cups placed inside its front**: the same port and
local tensor, cups placed in its discs and legs; the entries at the local tensor stay there. -/
theorem DiscInnerE.local_atom {p : List W} {a : A} {b : Body W A}
    {E : List (List Step × List W × (List Step × ℕ × π))} :
    ∀ {G : Disc W A} {EG : List (List Step × List W × (List Step × ℕ × π))} {τ : ℕ → ℕ},
      DiscInnerE K isDisc splitAt cutAt (.local p (some (.atom a)) b) E G EG τ →
      ∃ B, G = .local p (some (.atom a)) B ∧ BodyInsAt K b B τ ∧
        ∀ e ∈ E, e.1 ++ e.2.2.1 = [Step.compL] → isDisc e.2.2.2.2 = false →
          ∃ e' ∈ EG, e'.1 ++ e'.2.2.1 = [Step.compL] ∧ e'.2.2.2 = e.2.2.2
  | _, _, _, .refl _ _ => ⟨b, rfl, .refl _, fun e he hP _ => ⟨e, he, hP, rfl⟩⟩
  | _, _, _, .cup (F := F) (E' := E') n X k hprev hp h0 h1 hX => by
      obtain ⟨B, rfl, hB, hent⟩ := DiscInnerE.local_atom hprev
      have hfr : (Disc.front K (.local p (some (.atom a)) B)).length = (B.front K).length := by
        simp [Disc.front]
      have hpB : B.Placeable K n := by
        simp only [Disc.Placeable] at hp
        rcases hp with h | h | h
        · exact absurd h h0
        · omega
        · exact h
      refine ⟨B.insertCup K n X, ?_, .cup n X hB hpB (by omega) hX, fun e he hP hd => ?_⟩
      · rw [Disc.insertCup, if_neg h0, if_neg (by omega)]
      obtain ⟨e', he', hP', hk⟩ := hent e he hP hd
      have hnone : Disc.insId K (.local p (some (.atom a)) B) n X [Step.compL] = none := by
        cases hi : Disc.insId K (.local p (some (.atom a)) B) n X [Step.compL] with
        | none => rfl
        | some s =>
            obtain ⟨w, hw⟩ := Disc.insId_sub _ n X [Step.compL] s hi
            simp [Disc.term, Term.sub] at hw
      have hd' : isDisc e'.2.2.2.2 = false := by rw [hk]; exact hd
      have hT : Disc.insT K (.local p (some (.atom a)) B) n X [Step.compL] = [Step.compL] := by
        simp only [Disc.insT, if_neg h0, if_neg (show ¬ (Disc.front K (.local p (some (.atom a)) B)).length ≤ n by omega)]
      refine ⟨([Step.compL], e'.2.1, ([], e'.2.2.2)), ?_, by simp, hk⟩
      simp only [insEL, List.mem_cons, List.mem_flatMap]
      refine Or.inr ⟨e', he', ?_⟩
      simp only [insEnt, hd', Bool.false_eq_true, if_false, hP', hnone, hT]
      exact List.mem_singleton_self _

end Inner

end SymPlGH.Paper.Section14Composite

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations


section Bound

variable {P : PlusData} (ws : WordProgram)

/-- **A letter of a leaf of an expression** whose first leaf is `o`. -/
def LeafLet (c : CExpr P.R.signature) (o : ℕ) (x : ℕ × ℕ) : Prop :=
  ∃ e ∈ leavesFrom c o, e.1 = x.1 ∧ (x ∈ (runSrc ws e.2 e.1).map Prod.fst ∨ x ∈ (runTgt ws e.2 e.1).map Prod.fst)

private def lenSum (L : List (ℕ × CExpr P.R.signature)) : ℕ :=
  (L.map fun e => (runSrc ws e.2 0).length + (runTgt ws e.2 0).length).sum

private theorem lenSum_offset (c : CExpr P.R.signature) (o : ℕ) :
    lenSum ws (leavesFrom c o) = lenSum ws (leavesFrom c 0) := by
  unfold lenSum
  rw [leavesFrom_offset c o, List.map_map]
  rfl

private theorem leafLet_bound_aux : ∀ (c : CExpr P.R.signature) (o : ℕ) (x : ℕ × ℕ), LeafLet ws c o x →
    x.2 < lenSum ws (leavesFrom c o)
  | .comp f g, o, x, ⟨e, he, h1, h2⟩ => by
      simp only [leavesFrom, List.mem_append] at he
      simp only [lenSum, leavesFrom, List.map_append, List.sum_append] at ⊢
      rcases he with he | he
      · have := leafLet_bound_aux f o x ⟨e, he, h1, h2⟩; unfold lenSum at this; omega
      · have := leafLet_bound_aux g _ x ⟨e, he, h1, h2⟩; unfold lenSum at this; omega
  | .tensor f g, o, x, ⟨e, he, h1, h2⟩ => by
      simp only [leavesFrom, List.mem_append] at he
      simp only [lenSum, leavesFrom, List.map_append, List.sum_append] at ⊢
      rcases he with he | he
      · have := leafLet_bound_aux f o x ⟨e, he, h1, h2⟩; unfold lenSum at this; omega
      · have := leafLet_bound_aux g _ x ⟨e, he, h1, h2⟩; unfold lenSum at this; omega
  | .occ _, o, x, ⟨e, he, _, h2⟩ | .read _, o, x, ⟨e, he, _, h2⟩ | .select _, o, x, ⟨e, he, _, h2⟩
  | .table _ _ _, o, x, ⟨e, he, _, h2⟩ | .identity _, o, x, ⟨e, he, _, h2⟩ | .cup _, o, x, ⟨e, he, _, h2⟩
  | .cap _, o, x, ⟨e, he, _, h2⟩ => by
      simp only [leavesFrom, List.mem_singleton] at he
      subst he
      simp only [lenSum, leavesFrom, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      simp only [runSrc, runTgt, lettersAt, List.map_map, List.map_append, List.map_reverse, List.mem_append,
        List.mem_reverse, List.mem_map, List.mem_range, Function.comp_def, List.length_map, List.length_range,
        List.length_append, List.length_reverse, List.map_cons, List.map_nil, List.mem_cons,
        List.not_mem_nil, List.length_cons, List.length_nil, or_false] at h2 ⊢
      first
        | (rcases h2 with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ <;> simp only <;> omega)
        | (rcases h2 with ⟨a, ha, rfl⟩ | rfl <;> simp only <;> omega)
        | (rcases h2 with h2 | ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ <;> first | exact h2.elim | omega)

/-- **The letters of the leaves of an expression are below `letterBound`.** -/
theorem LeafLet.bound {c : CExpr P.R.signature} {o : ℕ} {x : ℕ × ℕ} (h : LeafLet ws c o x) :
    x.2 < letterBound ws c := by
  have := leafLet_bound_aux ws c o x h
  rw [lenSum_offset] at this
  exact this

theorem LeafLet.range {c : CExpr P.R.signature} {o : ℕ} {x : ℕ × ℕ} (h : LeafLet ws c o x) :
    o ≤ x.1 ∧ x.1 < o + leafCount c := by
  obtain ⟨e, he, h1, -⟩ := h
  rw [← h1]
  exact leavesFrom_bound c o e he

theorem leafLet_comp_left {f g : CExpr P.R.signature} {o : ℕ} {x : ℕ × ℕ} (h : LeafLet ws f o x) :
    LeafLet ws (.comp f g) o x := by
  obtain ⟨e, he, h1, h2⟩ := h
  exact ⟨e, by simp [leavesFrom, he], h1, h2⟩

theorem leafLet_comp_right {f g : CExpr P.R.signature} {o : ℕ} {x : ℕ × ℕ}
    (h : LeafLet ws g (o + leafCount f) x) : LeafLet ws (.comp f g) o x := by
  obtain ⟨e, he, h1, h2⟩ := h
  exact ⟨e, by simp [leavesFrom, he], h1, h2⟩

theorem leafLet_tensor_left {f g : CExpr P.R.signature} {o : ℕ} {x : ℕ × ℕ} (h : LeafLet ws f o x) :
    LeafLet ws (.tensor f g) o x := by
  obtain ⟨e, he, h1, h2⟩ := h
  exact ⟨e, by simp [leavesFrom, he], h1, h2⟩

theorem leafLet_tensor_right {f g : CExpr P.R.signature} {o : ℕ} {x : ℕ × ℕ}
    (h : LeafLet ws g (o + leafCount f) x) : LeafLet ws (.tensor f g) o x := by
  obtain ⟨e, he, h1, h2⟩ := h
  exact ⟨e, by simp [leavesFrom, he], h1, h2⟩

theorem leafLet_runSrc : ∀ (c : CExpr P.R.signature) (o : ℕ) (x : ℕ × ℕ), x ∈ (runSrc ws c o).map Prod.fst →
    LeafLet ws c o x
  | .comp f g, o, x, h => leafLet_comp_left ws (leafLet_runSrc f o x h)
  | .tensor f g, o, x, h => by
      simp only [runSrc, List.map_append, List.mem_append] at h
      rcases h with h | h
      · exact leafLet_tensor_left ws (leafLet_runSrc f o x h)
      · exact leafLet_tensor_right ws (leafLet_runSrc g _ x h)
  | .occ _, o, x, h | .read _, o, x, h | .select _, o, x, h | .table _ _ _, o, x, h | .identity _, o, x, h
  | .cup _, o, x, h | .cap _, o, x, h => by
      refine ⟨(o, _), by simp [leavesFrom], ?_, Or.inl h⟩
      simp [runSrc, lettersAt] at h <;> first
        | (obtain ⟨_, _, rfl⟩ := h; rfl)
        | (rcases h with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl)

theorem leafLet_runTgt : ∀ (c : CExpr P.R.signature) (o : ℕ) (x : ℕ × ℕ), x ∈ (runTgt ws c o).map Prod.fst →
    LeafLet ws c o x
  | .comp f g, o, x, h => leafLet_comp_right ws (leafLet_runTgt g _ x h)
  | .tensor f g, o, x, h => by
      simp only [runTgt, List.map_append, List.mem_append] at h
      rcases h with h | h
      · exact leafLet_tensor_left ws (leafLet_runTgt f o x h)
      · exact leafLet_tensor_right ws (leafLet_runTgt g _ x h)
  | .occ _, o, x, h | .read _, o, x, h | .select _, o, x, h | .table _ _ _, o, x, h | .identity _, o, x, h
  | .cup _, o, x, h | .cap _, o, x, h => by
      refine ⟨(o, _), by simp [leavesFrom], ?_, Or.inr h⟩
      simp [runTgt, lettersAt] at h <;> first
        | (obtain ⟨_, _, rfl⟩ := h; rfl)
        | (subst h; rfl)
        | (rcases h with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl)

theorem leafLet_compPairs : ∀ (c : CExpr P.R.signature) (o : ℕ) {A B : List (ℕ × ℕ)}, (A, B) ∈ compPairs ws c o →
    (∀ a ∈ A, LeafLet ws c o a) ∧ ∀ b ∈ B, LeafLet ws c o b
  | .comp f g, o, A, B, h => by
      simp only [compPairs, List.mem_cons, List.mem_append, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩ | h | h
      · exact ⟨fun a ha => leafLet_comp_left ws (leafLet_runTgt ws f o a ha),
          fun b hb => leafLet_comp_right ws (leafLet_runSrc ws g _ b hb)⟩
      · obtain ⟨h1, h2⟩ := leafLet_compPairs f o h
        exact ⟨fun a ha => leafLet_comp_left ws (h1 a ha), fun b hb => leafLet_comp_left ws (h2 b hb)⟩
      · obtain ⟨h1, h2⟩ := leafLet_compPairs g _ h
        exact ⟨fun a ha => leafLet_comp_right ws (h1 a ha), fun b hb => leafLet_comp_right ws (h2 b hb)⟩
  | .tensor f g, o, A, B, h => by
      simp only [compPairs, List.mem_append] at h
      rcases h with h | h
      · obtain ⟨h1, h2⟩ := leafLet_compPairs f o h
        exact ⟨fun a ha => leafLet_tensor_left ws (h1 a ha), fun b hb => leafLet_tensor_left ws (h2 b hb)⟩
      · obtain ⟨h1, h2⟩ := leafLet_compPairs g _ h
        exact ⟨fun a ha => leafLet_tensor_right ws (h1 a ha), fun b hb => leafLet_tensor_right ws (h2 b hb)⟩
  | .occ _, _, _, _, h | .read _, _, _, _, h | .select _, _, _, _, h | .table _ _ _, _, _, _, h
  | .identity _, _, _, _, h | .cup _, _, _, _, h | .cap _, _, _, _, h => by simp [compPairs] at h

end Bound

section Chain

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}
  {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H} {d : ℕ}
  {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms} {inProgram outP : CExpr P.R.signature → H}
  {X : CompressedExpansion P.R.signature} {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop}
  {cD : CExpr P.R.signature} {yD : List (Fin d)}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram ws
local notation "𝐊" => plusKinds Cat ws
local notation "𝐁" b:arg => flatten Cat ws (Body.term 𝐊 b)
local notation "𝐰" => WireMove T code act inProgram outP X 𝐖 passes 1 cD yD

/-- **The letter `k` of the target of the readout inside the local tensor of a readout without absorbed crossings** is
joined with move `1` to the letter of the front at the place of the leg `k`: through the crossing of the loop, the
identity of the string beside the cap and the identities of the legs. -/
theorem readCap_chain (hact : ∀ t, act t 1 = 1) (hpass : passes = plusPasses 𝐖) {e : CExpr P.R.signature}
    {B : Body Letter (Section14Composite.Piece P)} {s : Bool} {kR pR : ℕ} (hq : Cat.flatAddr ws pR < Cat.n1 ws)
    {oG iG vbG : ℕ} {lG : H}
    (hG : PosAtL outP 1 cD (.comp (readCapPiece Cat ws s kR pR e).expr (𝐁 B)) oG iG vbG lG)
    (hmB : ∀ k, movesPerm (srcMoves T code act inProgram outP X 𝐖 lG (𝐁 B)
      (vbG + nVars (readCapPiece Cat ws s kR pR e).expr) yD k) = 1)
    (hB : ∀ k z, ((runSrc 𝐖 (𝐁 B) (oG + leafCount (readCapPiece Cat ws s kR pR e).expr)).map Prod.fst)[k]? = some z →
      ((runTgt 𝐖 (𝐁 B) (oG + leafCount (readCapPiece Cat ws s kR pR e).expr)).map Prod.fst)[legPlace 𝐊 B k]? = some z)
    (hBl : (portWordAt 𝐖 (Cat.flatAddr ws pR, true)).length ≤
      (runSrc 𝐖 (𝐁 B) (oG + leafCount (readCapPiece Cat ws s kR pR e).expr)).length)
    {k : ℕ} (hk : k < (portWordAt 𝐖 (Cat.flatAddr ws pR, true)).length) {a : ℕ × ℕ}
    (ha : ((runTgt 𝐖 e (oG + 1)).map Prod.fst)[k]? = some a) :
    ∃ z, ((runTgt 𝐖 (.comp (readCapPiece Cat ws s kR pR e).expr (𝐁 B)) oG).map Prod.fst)[legPlace 𝐊 B k]? = some z ∧
      𝐰 a z 1 := by
  -- the passes of the text are those of the plus program
  have hc1 := colourPort_length (ws := ws) (leaf_colourLetter_mem Cat s true)
  have hc0 := colourPort_length (ws := ws) (leaf_colourLetter_mem Cat s false)
  have hE : (portWordAt 𝐖 (Cat.emptyAddr ws, false)).length = 0 := by simp [portWordAt, Cat.word_emptyAddr ws]
  obtain ⟨h1, h2, h3, h4⟩ := plusPasses_crossLeft1 Cat ws s false (Cat.flatAddr ws pR, true) hq hk
  set n := (portWordAt 𝐖 (Cat.flatAddr ws pR, true)).length with hn
  have hke : k < (runTgt 𝐖 e (oG + 1)).length := by
    have := (List.getElem?_eq_some_iff.mp ha).1; simpa using this
  set Le := leafCount e with hLe
  have hRC := hG.compL
  have hA := hRC.compL
  have hRP := hA.tens_r
  have hCL := hRP.compR
  -- band of the readout and the crossing
  have s1 : 𝐰 a (oG + 1 + (Le + 1) + 1, k) 1 := by
    refine hRP.wireBands.free hact (occFree_crossLeftRev Cat ws s false _) (k := k) ?_ ?_
    · simp only [runTgt, List.map_append, leafCount]
      rw [List.getElem?_append_left (by simpa using hke)]
      exact ha
    · simp [PlusCatalogue.crossLeft, PlusCatalogue.crossLeftRev, PlusCatalogue.crossLeft1, PlusCatalogue.idPorts,
        PlusCatalogue.crossProgram, runSrc, lettersAt, leafCount, h1, hE, hLe]
      exact List.getElem?_range (by omega)
  -- the crossing table of the loop
  set o₁ := oG + 1 + (Le + 1) + 1 with ho₁
  have s2 : 𝐰 (o₁, k) (o₁, (n + 1) + (k + 1)) 1 := by
    have hleaf : (o₁, Cat.crossProgram ws s false (Cat.flatAddr ws pR, true)) ∈ leavesFrom cD 0 := by
      apply leavesFrom_posAt hCL.posAt
      simp [PlusCatalogue.crossLeft, PlusCatalogue.crossLeftRev, PlusCatalogue.crossLeft1, PlusCatalogue.idPorts,
        PlusCatalogue.crossProgram, leavesFrom, leafCount, hLe, ho₁]
    have hst : StepJoins 𝐖 passes cD (.cross o₁ (k + 1)) (o₁, k) (o₁, (n + 1) + (k + 1)) := by
      refine ⟨Cat.crossLabel, (Cat.catAddr ws (Cat.flatAddr ws pR) true s false true, false),
        (Cat.catAddr ws (Cat.flatAddr ws pR) true s false false, false), hleaf, by rw [h2]; omega, hpass ▸ h4, ?_, ?_⟩
      · rw [h3]
      · rw [h1]
    have := WireMove.step (T := T) (code := code) (act := act) (inProgram := inProgram) (outP := outP) (X := X)
      (ρ := 1) (y := yD) hst
    simpa [stepPerm, stepMoves, movesPerm] using this
  -- the band inside the crossing, to the identity of the string
  set o₂ := o₁ + 2 with ho₂
  have s3 : 𝐰 (o₁, (n + 1) + (k + 1)) (o₂, k) 1 := by
    refine hCL.wireBands.free hact (by rfl) (k := k + 1) ?_ ?_
    · simp [PlusCatalogue.crossLeft, PlusCatalogue.crossLeftRev, PlusCatalogue.crossLeft1, PlusCatalogue.idPorts,
        PlusCatalogue.crossProgram, runTgt, lettersAt, leafCount, h2, hE, hLe, ho₁]
      exact ⟨k + 1, List.getElem?_range (by omega), by rw [h1]⟩
    · simp [PlusCatalogue.crossLeft, PlusCatalogue.crossLeftRev, PlusCatalogue.crossLeft1, PlusCatalogue.idPorts,
        PlusCatalogue.crossProgram, runSrc, lettersAt, leafCount, hc0, hLe, ho₁, ho₂]
      exact List.getElem?_range hk
  -- the band of the local tensor, to the identity of the string beside the cap
  set o₃ := o₂ + 2 with ho₃
  have s4 : 𝐰 (o₂, k) (o₃, k) 1 := by
    refine hRC.wireBands.free hact (by rfl) (k := k + 2) ?_ ?_
    · simp [readCapPiece, Section14Composite.readPiece, PlusCatalogue.crossLeft, PlusCatalogue.crossLeftRev, PlusCatalogue.crossLeft1,
        PlusCatalogue.idPorts, PlusCatalogue.crossProgram, runTgt, lettersAt, leafCount, hc0, hc1, hLe, ho₁, ho₂]
      exact List.getElem?_range hk
    · simp [readCapPiece, Section14Composite.readPiece, PlusCatalogue.crossLeft, PlusCatalogue.crossLeftRev, PlusCatalogue.crossLeft1,
        PlusCatalogue.idPorts, PlusCatalogue.crossProgram, runSrc, lettersAt, leafCount, hc0, hc1, hLe, ho₁, ho₂, ho₃]
      exact ⟨List.getElem?_range hk, by omega⟩
  -- the band of the disc, to the legs
  have hlc : leafCount (readCapPiece Cat ws s kR pR e).expr = Le + 8 := by
    simp [readCapPiece, Section14Composite.readPiece, PlusCatalogue.crossLeft, PlusCatalogue.crossLeftRev,
      PlusCatalogue.crossLeft1, PlusCatalogue.idPorts, PlusCatalogue.crossProgram, leafCount, hLe]
    omega
  have hkB : k < (runSrc 𝐖 (𝐁 B) (oG + leafCount (readCapPiece Cat ws s kR pR e).expr)).length := by omega
  obtain ⟨zB, hzB⟩ : ∃ zB, ((runSrc 𝐖 (𝐁 B) (oG + leafCount (readCapPiece Cat ws s kR pR e).expr)).map
      Prod.fst)[k]? = some zB := ⟨_, List.getElem?_eq_getElem (by simpa using hkB)⟩
  have s5 : 𝐰 (o₃, k) zB 1 := by
    have h5 : 𝐰 (o₃, k) zB (movesPerm (srcMoves T code act inProgram outP X 𝐖 lG (𝐁 B)
        (vbG + nVars (readCapPiece Cat ws s kR pR e).expr) yD k)) := hG.wireBands.here ?_ hzB
    · rwa [hmB k] at h5
    · simp [readCapPiece, Section14Composite.readPiece, PlusCatalogue.crossLeft, PlusCatalogue.crossLeftRev,
        PlusCatalogue.crossLeft1, PlusCatalogue.idPorts, PlusCatalogue.crossProgram, runTgt, lettersAt, leafCount,
        hc0, hc1, hLe, ho₁, ho₂, ho₃]
      exact ⟨List.getElem?_range hk, by omega⟩
  refine ⟨zB, ?_, ?_⟩
  · simp only [runTgt]
    exact hB k zB hzB
  · simpa using ((((s1.trans s2).trans s3).trans s4).trans s5)

end Chain

section Top

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}
  {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H} {d : ℕ}
  {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}

open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram ws
local notation "𝐢" => inPC T P.X 𝐖
local notation "𝐨" => outPC T P.X 𝐖
local notation "𝐭" => topCL code act 𝐢 𝐨

theorem readCap_colour_io (hσc : ∀ s c, T.σ (P.X.letterOf (Cat.colourLetter s c)) = 1) (s c : Bool) :
    𝐨 (.identity (Cat.colourPort ws s c)) = 1 ∧ 𝐢 (.identity (Cat.colourPort ws s c)) = 1 := by
  have h : ColW Cat ((portWordAt 𝐖 (Cat.colourPort ws s c)).map P.X.letterOf) := by
    rw [PlusCatalogue.colourPort, portWordAt_leafAddrD (Cat.colourLetter_mem s c)]
    exact colW_single s c
  exact ⟨wordPerm_colW T hσc h, wordPerm_colW T hσc h⟩

/-- **The top label of the local tensor of a readout without absorbed crossings** is that of the readout, when the
crossing of the loop reads the letters of the readout and the colour letters have permutation one. -/
theorem topCL_readCap (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hσc : ∀ s c, T.σ (P.X.letterOf (Cat.colourLetter s c)) = 1) {s : Bool} {kR pR : ℕ} {e : CExpr P.R.signature}
    (hq : Cat.flatAddr ws pR < Cat.n1 ws)
    (hlet : outLettersC P.X 𝐖 (.tensor e (.identity (Cat.colourPort ws s false))) =
      inLettersC P.X 𝐖 (Cat.crossLeft ws s false [(Cat.flatAddr ws pR, true)])) (y : List (Fin d)) (ρ : H) :
    𝐭 (readCapPiece Cat ws s kR pR e).expr y ρ = 𝐭 e (y.take (nVars e)) ρ := by
  obtain ⟨o0, i0⟩ := readCap_colour_io (T := T) (ws := ws) hσc s false
  obtain ⟨o1, i1⟩ := readCap_colour_io (T := T) (ws := ws) hσc s true
  have hw := Cat.word_catAddr ws (Cat.flatAddr ws pR) hq true s false true
  have hcw : (Cat.plusProgram ws).word (Cat.portNode ws (Cat.flatAddr ws pR) true) =
      portWordAt 𝐖 (Cat.flatAddr ws pR, true) := PlusCatalogue.word_portNode Cat ws _ hq true
  have hcol : T.σ (P.X.letterOf (Cat.colourLetter s false)) = 1 := hσc s false
  -- the output of the crossing and of the cap side is the string of the node
  have hCLo : 𝐨 (Cat.crossLeft ws s false [(Cat.flatAddr ws pR, true)]) =
      wordPerm T.σ ((portWordAt 𝐖 (Cat.flatAddr ws pR, true)).map P.X.letterOf) := by
    simp [outPC, PlusCatalogue.crossLeft, PlusCatalogue.crossLeftRev, outLettersC, wordPerm_append,
      PlusCatalogue.colourPort, portWordAt_leafAddrD (Cat.colourLetter_mem s false), hcol]
  have hCLi : 𝐨 (.tensor e (.identity (Cat.colourPort ws s false))) =
      wordPerm T.σ ((portWordAt 𝐖 (Cat.flatAddr ws pR, true)).map P.X.letterOf) := by
    rw [outPC, hlet]
    simp [PlusCatalogue.crossLeft, PlusCatalogue.crossLeftRev, PlusCatalogue.crossLeft1, PlusCatalogue.crossProgram,
      PlusCatalogue.idPorts, inLettersC, portWordAt, hw, hcw, wordPerm_append, hcol, Cat.word_emptyAddr ws]
  have hBco : 𝐨 (.tensor (.cap (Cat.colourPort ws s false)) (.identity (Cat.flatAddr ws pR, true))) =
      wordPerm T.σ ((portWordAt 𝐖 (Cat.flatAddr ws pR, true)).map P.X.letterOf) := by
    simp [outPC, outLettersC]
  have hAo : 𝐨 (.tensor (.identity (Cat.colourPort ws s true))
      (Section14Composite.readPiece Cat ws s kR pR e).expr) =
      wordPerm T.σ ((portWordAt 𝐖 (Cat.flatAddr ws pR, true)).map P.X.letterOf) := by
    rw [outPC_tensor, o1, mul_one]
    exact hCLo
  have tw : ∀ (a : H) (ρ : H), permTwist a a ρ = 1 := fun a ρ => by simp [permTwist]
  have tc : ∀ (f g : CExpr P.R.signature) (y : List (Fin d)) (ρ : H), 𝐭 (.comp f g) y ρ =
      𝐭 g (y.drop (nVars f)) ρ * act (permTwist (𝐨 f) (𝐨 g) ρ) (𝐭 f (y.take (nVars f)) ρ) := fun _ _ _ _ => rfl
  have tt : ∀ (f g : CExpr P.R.signature) (y : List (Fin d)) (ρ : H), 𝐭 (.tensor f g) y ρ =
      𝐭 f (y.take (nVars f)) (permLift (𝐨 g) ρ) *
        act (permTwist (𝐢 f) (𝐨 f) (permLift (𝐨 g) ρ)) (𝐭 g (y.drop (nVars f)) ρ) := fun _ _ _ _ => rfl
  change 𝐭 (.comp (.tensor (.identity (Cat.colourPort ws s true))
      (.comp (.tensor e (.identity (Cat.colourPort ws s false))) (Cat.crossLeft ws s false [(Cat.flatAddr ws pR, true)])))
    (.tensor (.cap (Cat.colourPort ws s false)) (.identity (Cat.flatAddr ws pR, true)))) y ρ = _
  rw [tc, topCL_occFree code act 𝐢 𝐨 hact _ rfl, one_mul, hBco]
  rw [show 𝐨 (.tensor (.identity (Cat.colourPort ws s true))
      (.comp (.tensor e (.identity (Cat.colourPort ws s false))) (Cat.crossLeft ws s false [(Cat.flatAddr ws pR, true)])))
      = wordPerm T.σ ((portWordAt 𝐖 (Cat.flatAddr ws pR, true)).map P.X.letterOf) from hAo, tw, hone]
  rw [topCL_tensor_free_left code act 𝐢 𝐨 hone hact _ _ rfl (by rw [i1, o1])]
  rw [tc, topCL_occFree code act 𝐢 𝐨 hact (Cat.crossLeft ws s false [(Cat.flatAddr ws pR, true)])
    (occFree_crossLeftRev Cat ws s false _), one_mul, hCLi, hCLo, tw, hone]
  rw [tt, topCL_occFree code act 𝐢 𝐨 hact (.identity (Cat.colourPort ws s false)) rfl, hact, mul_one, o0]
  simp only [permLift, inv_one, one_mul, nVars, CExpr.varKinds, List.length_append, List.length_nil, Nat.zero_add,
    Nat.add_zero, List.drop_zero, List.take_take]
  have hclv : (Cat.crossLeft ws s false [(Cat.flatAddr ws pR, true)]).varKinds = [] := by
    simp [PlusCatalogue.crossLeft, PlusCatalogue.crossLeftRev, PlusCatalogue.crossLeft1, PlusCatalogue.crossProgram,
      PlusCatalogue.idPorts, CExpr.varKinds]
  simp [hclv]
end Top

section CopyL

variable {P : PlusData} {RT : RecordDatum P.L} {H : Type} [Group H]
  {T : LiftedLetters RT P.R.letters H} {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {inProgram outP : CExpr P.R.signature → H} {X : CompressedExpansion P.R.signature} {ws : WordProgram}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {lm : ℕ × ℕ → ℕ × ℕ} {U : ℕ × ℕ → Prop}
  {cT cD e : CExpr P.R.signature} {yT yD : List (Fin d)} {oT oD iT iD vbT vbD : ℕ} {lT lD : H}

/-- **A part matched with its copy in the second text**, the letter map known at the letters of the leaves of the
part only (numbers below `letterBound`). -/
theorem TSideSim.copyL (ht : PosAt cT e oT iT vbT) (hd : PosAtL outP 1 cD e oD iD vbD lD)
    (hone : BandsOne T code act inProgram outP X ws e)
    (hlm : ∀ x : ℕ × ℕ, oT ≤ x.1 → x.1 < oT + leafCount e → x.2 < letterBound ws e → U x →
      lm x = (oD + (x.1 - oT), x.2))
    (hsel : ∀ f, selAfterOcc f e = false)
    (hpass : ∀ l s t j, passes l s t j → tableCont ws s (portWordAt ws s).length j = j - 1) :
    TSideSim T code act inProgram outP X ws passes lm U cT cD yT yD e oT vbT lT := by
  classical
  let lm' : ℕ × ℕ → ℕ × ℕ := fun x => if x.2 < letterBound ws e then lm x else (oD + (x.1 - oT), x.2)
  have hlm' : ∀ x : ℕ × ℕ, oT ≤ x.1 → x.1 < oT + leafCount e → U x → lm' x = (oD + (x.1 - oT), x.2) := by
    intro x h1 h2 hu
    by_cases hb : x.2 < letterBound ws e
    · simp only [lm', hb, if_true]; exact hlm x h1 h2 hb hu
    · simp only [lm', hb, if_false]
  have h' := TSideSim.copy (passes := passes) (yT := yT) (yD := yD) (lT := lT) ht hd hone hlm' hsel
  have heq : ∀ x, x.2 < letterBound ws e → lm' x = lm x := fun x hx => by simp only [lm', hx, if_true]
  refine ⟨fun i A B k a b hi ha hb hua hub => ?_, fun st x z hs hn hlo hhi hux huz => ?_⟩
  · have hm := h'.bands i A B k a b hi ha hb hua hub
    obtain ⟨hA, hB⟩ := leafLet_compPairs ws e oT (List.mem_of_getElem? hi)
    rwa [heq a (hA a (List.mem_of_getElem? ha)).bound, heq b (hB b (List.mem_of_getElem? hb)).bound] at hm
  · have hm := h'.leaves st x z hs hn hlo hhi hux huz
    suffices hxz : x.2 < letterBound ws e ∧ z.2 < letterBound ws e by
      rwa [heq x hxz.1, heq z hxz.2] at hm
    cases st with
    | band i k => exact (hn i k rfl).elim
    | cross o' j =>
        obtain ⟨l, sp, tp, hle, hj, hps, rfl, rfl⟩ := hs
        have hin := ht.leaf_of_range hle hlo hhi
        have hz : LeafLet ws e oT (o', (portWordAt ws sp).length + j) :=
          ⟨(o', .table l sp tp), hin, rfl, Or.inr (by simp [runTgt]; exact hj)⟩
        have hzb := hz.bound
        refine ⟨?_, hzb⟩
        simp only [hpass l sp tp j hps]
        simp only at hzb
        omega
    | read o' =>
        obtain ⟨⟨a, ha | ha⟩, rfl, rfl⟩ := hs
        · have hin := ht.leaf_of_range ha hlo hhi
          exact ⟨(LeafLet.bound ws (x := (o', 1)) ⟨(o', .read a), hin, rfl, Or.inr (by simp [runTgt])⟩),
            (LeafLet.bound ws (x := (o', 0)) ⟨(o', .read a), hin, rfl, Or.inl (by simp [runSrc, lettersAt])⟩)⟩
        · have hin := ht.leaf_of_range (freeSelects_sub _ _ _ ha) hlo hhi
          exact ⟨(LeafLet.bound ws (x := (o', 1)) ⟨(o', .select [a]), hin, rfl, Or.inr (by simp [runTgt])⟩),
            (LeafLet.bound ws (x := (o', 0)) ⟨(o', .select [a]), hin, rfl, Or.inl (by simp [runSrc, lettersAt])⟩)⟩

end CopyL

section Legs

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram ws
local notation "𝐊" => plusKinds Cat ws
local notation "𝐅" δ:arg => flatten Cat ws (Disc.term 𝐊 δ)
local notation "𝐁" b:arg => flatten Cat ws (Body.term 𝐊 b)

/-- **The source and the target of a string of legs with discs made of cups**: the source reads the letters of the
legs, and the letter `k` of the source is the letter of the target at the place `legPlace k`. -/
theorem legs_run (hcup : ∀ C, CupImg 𝐊 C → BendsListed Cat (C.term 𝐊) → (∀ o, runSrc 𝐖 (𝐅 C) o = []) ∧
      ∀ o, (runTgt 𝐖 (𝐅 C) o).length = (C.front 𝐊).length) :
    ∀ (B : Body Letter (Section14Composite.Piece P)), CupDiscs 𝐊 B → PartsDen Cat ws (B.term 𝐊) → ∀ o,
      (runSrc 𝐖 (𝐁 B) o).length = legLen B ∧
      ∀ k z, ((runSrc 𝐖 (𝐁 B) o).map Prod.fst)[k]? = some z →
        ((runTgt 𝐖 (𝐁 B) o).map Prod.fst)[legPlace 𝐊 B k]? = some z
  | .nil, _, hd, o => by
      simp only [Body.term, flatten, legPlace, legLen]
      refine ⟨?_, fun k z hz => by rw [← runSrc_idPortsR]; exact hz⟩
      rw [runSrc_idPortsR, bandIds_tgt Cat ws [] (partsDen_ident_iff.mp hd) o]; rfl
  | .disc d r, hc, hd, o => by
      obtain ⟨hdd, hdr⟩ := partsDen_tensor_iff.mp hd
      obtain ⟨hs, ht⟩ := hcup d hc.1 (BendsListed.of_targets Cat fun a ha => (hdd.1 a ha).2.2)
      obtain ⟨hl, hr⟩ := legs_run hcup r hc.2 hdr (o + leafCount (𝐅 d))
      simp only [Body.term, flatten, runSrc, runTgt, hs, List.nil_append, legPlace, legLen] at hl hr ⊢
      refine ⟨hl, fun k z hz => ?_⟩
      rw [List.map_append, List.getElem?_append_right (by simp [ht]), List.length_map, ht,
        Nat.add_sub_cancel_left]
      exact hr k z hz
  | .leg w r, hc, hd, o => by
      obtain ⟨hdw, hdr⟩ := partsDen_tensor_iff.mp hd
      have hw := bandIds_tgt Cat ws w (partsDen_ident_iff.mp hdw) o
      have hws : (runSrc 𝐖 (Cat.idPorts ws (Section14Composite.leafPorts Cat ws w)) o).length = w.length := by
        rw [runSrc_idPortsR]; exact hw
      obtain ⟨hl, hr⟩ := legs_run hcup r hc hdr (o + leafCount (flatten Cat ws (.ident w)))
      simp only [Body.term, flatten, runSrc, runTgt, legPlace, legLen] at hl hr ⊢
      refine ⟨by rw [List.length_append, hws, hl], fun k z hz => ?_⟩
      rw [List.map_append] at hz ⊢
      by_cases hk : k < w.length
      · rw [if_pos hk, List.getElem?_append_left (by simp [hw, hk])]
        rw [List.getElem?_append_left (by simp [hws, hk]), runSrc_idPortsR] at hz
        exact hz
      · rw [if_neg hk, List.getElem?_append_right (by simp [hw]), List.length_map, hw,
          Nat.add_sub_cancel_left]
        rw [List.getElem?_append_right (by simp [hws]; omega), List.length_map, hws] at hz
        exact hr _ z hz

end Legs

end SymPlGH.Paper.Section14Record

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

section Readout0

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}
  {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {cands : Bool → List Letter}
  {ext : ExtLetterEs} {extMap : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ)}
  {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H} {d : ℕ}
  {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms} {inProgram outP : CExpr P.R.signature → H}
  {X : CompressedExpansion P.R.signature} {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {U : ℕ × ℕ → Prop}
  {yT yD : List (Fin d)} {Δr : Disc Letter (Section14Composite.Piece P)}
  {extCov : ℕ → ℕ → List ℕ → ℕ × ℕ → Prop}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐊" => plusKinds Cat r.program
local notation "𝐜𝐃" => flatten Cat r.program (Δr.term (𝐊))
local notation "𝐄" => (Record.letterEs' Cat K r leg cands ext r.rootNode 0).1
local notation "𝐌" => Record.letterMapD' Cat K r leg cands ext extMap 𝐜𝐃
local notation "rleg" => Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)
local notation "𝐅" δ:arg => flatten Cat r.program (Disc.term 𝐊 δ)

/-- The expansion and the disc of a listed readout without absorbed crossings. -/
theorem readout0_parts {i : ℕ} {s : Bool} {a k p j : ℕ} {G : List ℕ} {tm : CExpr P.R.signature} {jt : ℕ}
    {D : Disc Letter (Section14Composite.Piece P)} {jd : ℕ}
    (hleg : ∀ j o a, rleg i j o a = leg i j o a)
    (htm : Cat.treeMap r.program (rleg) i s (.readout a k p 0) j = some (tm, jt))
    (hD : detTree Cat r.program leg i s (.readout a k p 0) j G = some (D, jd)) :
    ∃ kk, Cat.readout s k = some kk ∧
      tm = Cat.wrapOcc r.program (leg i j) kk [Cat.colourLetter s false] (Cat.wl (Cat.readoutWire s k)) ∧
      D = readDisc0 Cat r.program s k p tm ∧
      Cat.readoutMap r.program (rleg) i s k 0 p j = some tm := by
  have hlegf : rleg i j = leg i j := funext fun o => funext fun a => hleg j o a
  simp only [PlusCatalogue.treeMap, PlusCatalogue.readoutMap, PlusCatalogue.occSelAt, PlusCatalogue.occAt,
    Option.map_map, Option.map_eq_some_iff, Function.comp_def, Prod.mk.injEq] at htm
  simp only [detTree, detRead, PlusCatalogue.occSelAt, PlusCatalogue.occAt,
    Option.map_map, Option.map_eq_some_iff, Function.comp_def, Prod.mk.injEq] at hD
  obtain ⟨kk, hkk, rfl, -⟩ := htm
  obtain ⟨kk', hkk', rfl, -⟩ := hD
  rw [hkk] at hkk'
  cases hkk'
  refine ⟨kk, hkk, by rw [hlegf], by rw [hlegf], ?_⟩
  simp [PlusCatalogue.readoutMap, PlusCatalogue.occSelAt, PlusCatalogue.occAt, hkk]

/-- The disc inside the cups placed at the ends of the front is a disc of the family. -/
theorem EndWrap.famAt {G F : Disc Letter (Section14Composite.Piece P)} {Wp : List Step} {s : ℕ → ℕ}
    (hw : EndWrap 𝐊 G F Wp s) : FamDiscAt F Wp G := by
  induction hw with
  | refl => exact .self
  | left p C _ _ ih => exact .body (.discR (.disc ih))
  | right p C _ _ ih => exact .body (.disc ih)

/-- **A string of legs with discs made of cups has no variables and no local tensors.** -/
theorem body_plain (hcupB : ∀ C, CupImg 𝐊 C → BendsListed Cat (C.term 𝐊) → Blank T X 𝐖 (𝐅 C)) :
    ∀ B : Body Letter (Section14Composite.Piece P), CupDiscs 𝐊 B → BendsListed Cat (B.term 𝐊) →
      (flatten Cat r.program (B.term 𝐊)).varKinds = [] ∧ OccFree (flatten Cat r.program (B.term 𝐊)) = true
  | .nil, _, _ => by
      obtain ⟨h1, h2, -⟩ := ins_id_plain Cat r.program T []
      exact ⟨h1, h2.occFree⟩
  | .disc d r', hc, hb => by
      obtain ⟨-, -, hv, ho⟩ := hcupB d hc.1 fun a ha => hb a (by simp [Body.term, Term.parts, ha])
      obtain ⟨h1, h2⟩ := body_plain hcupB r' hc.2 fun a ha => hb a (by simp [Body.term, Term.parts, ha])
      simp only [Body.term, flatten, CExpr.varKinds, OccFree, hv, h1, ho.occFree, h2, List.nil_append, Bool.and_self,
        and_self]
  | .leg w r', hc, hb => by
      obtain ⟨g1, g2, -⟩ := ins_id_plain Cat r.program T w
      obtain ⟨h1, h2⟩ := body_plain hcupB r' hc fun a ha => hb a (by simp [Body.term, Term.parts, ha])
      simp only [Body.term, flatten, CExpr.varKinds, OccFree, g1, h1, g2.occFree, h2, List.nil_append, Bool.and_self,
        and_self]

/-- The cups placed at the ends of the front of a disc add no variables. -/
theorem EndWrap.varKinds_eq (hcupB : ∀ C, CupImg 𝐊 C → BendsListed Cat (C.term 𝐊) → Blank T X 𝐖 (𝐅 C))
    (he : Blank T X 𝐖 (flatten Cat r.program (.ident []))) {G F : Disc Letter (Section14Composite.Piece P)}
    {Wp : List Step} {s : ℕ → ℕ} (hw : EndWrap 𝐊 G F Wp s) (hb : BendsListed Cat (F.term 𝐊)) :
    (𝐅 F).varKinds = (𝐅 G).varKinds := by
  have he1 : (Cat.idPorts r.program (Section14Composite.leafPorts Cat r.program [])).varKinds = [] := he.2.2.1
  induction hw with
  | refl => rfl
  | @left F Wp s p C _ hC ih =>
      simp only [Disc.term, Body.term, flatten, CExpr.varKinds, (hcupB C hC (bendsListed_endL hb).1).2.2.1,
        ih (bendsListed_endL hb).2, he1, List.nil_append,
        List.append_nil]
  | @right F Wp s p C _ hC ih =>
      simp only [Disc.term, Body.term, flatten, CExpr.varKinds, (hcupB C hC (bendsListed_endR hb).1).2.2.1,
        ih (bendsListed_endR hb).2, he1, List.nil_append,
        List.append_nil]

theorem occFree_readsAt_stdLegS (sel starts : ℕ → ℕ → ℕ → Bool) (i j : ℕ) :
    ∀ (off : ℕ) (w : Word), OccFree (Cat.readsAt r.program (Cat.stdLegS r.program sel starts i j) off w) = true
  | _, [] => rfl
  | off, a :: w => by
      simp only [PlusCatalogue.readsAt, OccFree, occFree_readsAt_stdLegS sel starts i j (off + 1) w, Bool.and_true]
      unfold PlusCatalogue.stdLegS PlusCatalogue.stdLeg
      split_ifs <;> rfl

/-- **The typing of the local tensor of a readout without absorbed crossings**: its output is the string of the
readout, and its composites are typed by letters. -/
theorem readCap_typing {s : Bool} {kR pR : ℕ} {e : CExpr P.R.signature}
    (h : CDen 𝐖 (readCapPiece Cat r.program s kR pR e).expr (pieceVal 𝐖 (readCapPiece Cat r.program s kR pR e))) :
    outLettersC P.X 𝐖 (readCapPiece Cat r.program s kR pR e).expr =
        (Cat.wl (Cat.readoutWire s kR)).map P.X.letterOf ∧
      LetTyped P.X 𝐖 (readCapPiece Cat r.program s kR pR e).expr := by
  obtain ⟨E, ps, hE, -⟩ := h
  refine ⟨?_, letTyped_of_expandVars P.X 𝐖 _ hE⟩
  have := outLettersC_spec P.X 𝐖 _ hE
  rw [← this]
  exact congrArg (List.map P.X.letterOf) (pieceVal_spec (pw := 𝐖) (readCapPiece Cat r.program s kR pR e)).2

/-- **The readout base of a detached tree** (a listed readout without absorbed crossings): its expansion, the readout
`e` with its legs, is simulated by the written-out disc of the readout (`readDisc0`, `e` copied into its local tensor
at the leaf `1`), up to the places moved by the cups placed later in its front; the letters of its target are joined
to the front through the crossing of the loop and the legs with move `1`. -/
theorem Record.detSubInv_readout0 (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    (hσc : ∀ s c, T.σ (P.X.letterOf (Cat.colourLetter s c)) = 1) (hX : X = P.X)
    (hinP : inProgram = inPC T X 𝐖) (houtP : outP = outPC T X 𝐖) (hpass : passes = plusPasses 𝐖)
    (hU : ∀ x, U x → colAt Cat r.program (leavesFrom (Record.plusD Cat K r) 0) x = false)
    {i : ℕ} (hleg : ∀ j o a, rleg i j o a = leg i j o a)
    (hext : ∀ base o tag args x y, extMap base o tag args x = some y → extCov o tag args x)
    (hap : 𝐄.Pairwise (CoverApart extCov))
    (hmap1 : ∀ base o args x, extMap base o rotOneTag args x = extMapOne base o rotOneTag args x)
    (hcup : ∀ C, CupImg 𝐊 C → BendsListed Cat (C.term 𝐊) →
      Blank T X 𝐖 (𝐅 C) ∧ ∀ o', (runTgt 𝐖 (𝐅 C) o').length = (C.front 𝐊).length)
    (he0 : Blank T X 𝐖 (flatten Cat r.program (.ident [])))
    (hd : PartsDen Cat r.program (Δr.term 𝐊))
    {s : Bool} {a k p j oT : ℕ} {G : List ℕ} (hp : p < r.program.length) :
    Record.DetSubInv Cat K r leg cands ext extMap T code act inProgram outP X passes U yT yD Δr i s
      (.readout a k p 0) j oT G := by
  subst hX hinP houtP
  intro tm jt D jd htm hD
  obtain ⟨kk, hkk, htmE, rfl, hRM⟩ := readout0_parts hleg htm hD
  have hlegf : rleg i j = leg i j := funext fun o => funext fun a => hleg j o a
  have hWl : Cat.Listed (Cat.wl (Cat.readoutWire s k)) := fun a ha => Cat.wl_listed _ a ha
  have hocc : Cat.occAt r.program (rleg) i j (Cat.readout s k) [Cat.colourLetter s false]
      (Cat.wl (Cat.readoutWire s k)) = some tm := by
    simpa [PlusCatalogue.readoutMap, PlusCatalogue.occSelAt] using hRM
  have hout : outLettersC P.X 𝐖 tm = (Cat.wl (Cat.readoutWire s k)).map P.X.letterOf :=
    occAt_out (legLetters_stdLegS _ _ i) hWl hocc
  have hcupB : ∀ C, CupImg 𝐊 C → BendsListed Cat (C.term 𝐊) → Blank T P.X 𝐖 (𝐅 C) :=
    fun C hC hb => (hcup C hC hb).1
  have hbr : BendsListed Cat (Δr.term 𝐊) := BendsListed.of_targets Cat fun a ha => (hd.1 a ha).2.2
  have hlenT : ∀ o, (runTgt 𝐖 tm o).length = (Cat.wl (Cat.readoutWire s k)).length := fun o => by
    rw [length_runTgt_outLettersC (X := P.X), hout, List.length_map]
  refine ⟨⟨fun o => ?_, ?_⟩, ?_⟩
  · rw [hlenT]; simp [readDisc0, Disc.front, Body.front]
  · rintro Pth F σ E' ⟨hfam, hins, -⟩
    obtain ⟨G', EG, Wp, sW, τ, hw, hin, -, -⟩ := DiscInsE.inner hins
    obtain ⟨B, rfl, hB, -⟩ := DiscInnerE.local_atom (by exact hin)
    obtain ⟨hcd, -, -⟩ := hB.legs
    have hbF : BendsListed Cat (F.term 𝐊) := FamDiscAt.bendsListed hfam hbr
    have hbG := EndWrap.bendsListed_inner hw hbF
    have hbB : BendsListed Cat (B.term 𝐊) := fun a ha => hbG a (by simp [Disc.term, Term.parts, ha])
    rw [nVars, nVars, EndWrap.varKinds_eq hcupB he0 hw hbF]
    have hclv : (Cat.crossLeft r.program s false [(Cat.flatAddr r.program p, true)]).varKinds = [] := by
      simp [PlusCatalogue.crossLeft, PlusCatalogue.crossLeftRev, PlusCatalogue.crossLeft1, PlusCatalogue.crossProgram,
        PlusCatalogue.idPorts, CExpr.varKinds]
    simp [Disc.term, flatten, readCapPiece, Section14Composite.readPiece, CExpr.varKinds, (body_plain hcupB B hcd hbB).1,
      hclv]
  · intro iT vbT lT hT Pth F σ E' hlink iD vbD lD hF hl hseg
    obtain ⟨hfam, hins, hroot⟩ := hlink
    obtain ⟨G', EG, Wp, sW, τ, hw, hin, hστ, hund⟩ := DiscInsE.inner hins
    obtain ⟨B, rfl, hB, hent⟩ := DiscInnerE.local_atom (by exact hin)
    obtain ⟨hcd, hll, hτ⟩ := hB.legs
    set rc := readCapPiece Cat r.program s k p tm with hrc
    set Wr := Cat.wl (Cat.readoutWire s k) with hWr
    have htmR : tm = Cat.wrapOcc r.program (rleg i j) kk [Cat.colourLetter s false] Wr := by rw [htmE, hlegf]
    -- the parts of the disc denote
    have hdG : PartsDen Cat r.program ((Disc.local (detPort Cat s) (some (.atom rc)) B).term 𝐊) :=
      (EndWrap.famAt hw).partsDen (hfam.partsDen hd)
    obtain ⟨hdA, hdB⟩ := partsDen_comp_iff.mp hdG
    obtain ⟨hrcD, -, -⟩ := hdA.1 rc (by simp [Term.parts])
    obtain ⟨hrcO, hLT⟩ := readCap_typing hrcD
    have hlet : outLettersC P.X 𝐖 (.tensor tm (.identity (Cat.colourPort r.program s false))) =
        inLettersC P.X 𝐖 (Cat.crossLeft r.program s false [(Cat.flatAddr r.program p, true)]) := hLT.1.2.2.2
    have hq : Cat.flatAddr r.program p < Cat.n1 r.program := flatAddr_lt_n1_of (Cat := Cat) (ws := r.program) hp
    have hWq : Wr.length = (portWordAt 𝐖 (Cat.flatAddr r.program p, true)).length := by
      have := congrArg List.length hrcO
      simp [hrc, readCapPiece, outLettersC] at this
      rw [hWr]; omega
    have hBL : BendsListed Cat (B.term 𝐊) := BendsListed.of_targets Cat (fun a ha => (hdB.1 a ha).2.2)
    have hag := BodyIns.agree (code := code) hact hone hσ hB.forget hBL
    obtain ⟨hBv, hBo⟩ := body_plain hcupB B hcd hBL
    have hbF : BendsListed Cat (F.term 𝐊) := FamDiscAt.bendsListed hfam hbr
    -- positions
    set oF := compressedBase 𝐜𝐃 Pth 0 with hoF
    set oG := compressedBase (𝐅 F) Wp oF with hoG
    obtain ⟨iG, hGpos⟩ := EndWrap.posAtL_L hcupB he0 hw hbF oF iD vbD lD hF
    have hG' : PosAtL (outPC T P.X 𝐖) 1 𝐜𝐃 (.comp rc.expr (flatten Cat r.program (B.term 𝐊))) oG iG vbD lD :=
      hGpos
    have hEpos : PosAtL (outPC T P.X 𝐖) 1 𝐜𝐃 tm (oG + 1) _ vbD _ := hG'.compL.compL.tens_r.compL.tens_l
    -- the letter map at the letters of the readout
    have hlm : ∀ x : ℕ × ℕ, oT ≤ x.1 → x.1 < oT + leafCount tm → x.2 < letterBound 𝐖 tm →
        𝐌 x = (oG + 1 + (x.1 - oT), x.2) := by
      intro x hlo hhi hb
      have hsubD : ((readDisc0 Cat r.program s k p tm).term 𝐊).sub [Step.compL] = some (.atom rc) := rfl
      have him : detTreeImg Cat r.program (rleg) i s (.readout a k p 0) j oT G [] x =
          some ([Step.compL], 1 + (x.1 - oT), x.2) := by
        simp [detTreeImg, detReadImg, hRM, hlo, hhi]
      have hmem : partL [Step.compL] x.1 (.ext rotOneTag [x.2, 1 + (x.1 - oT), x.2]) ∈
          detSubEntries Cat r tm (readDisc0 Cat r.program s k p tm) oT
            (detTreeImg Cat r.program (rleg) i s (.readout a k p 0) j oT G []) := by
        have h := idxEntries_mem (o := oT) (nLeaves := leafCount tm) (bound := letterBound 𝐖 tm)
          (idx := fun x => ((detTreeImg Cat r.program (rleg) i s (.readout a k p 0) j oT G [] x).filter
            fun dI => isAtomB (((readDisc0 Cat r.program s k p tm).term 𝐊).sub dI.1)).map fun _ => Nat.pair x.1 x.2)
          (tgt := fun j' => ((detTreeImg Cat r.program (rleg) i s (.readout a k p 0) j oT G [] (Nat.unpair j')).filter
            fun dI => isAtomB (((readDisc0 Cat r.program s k p tm).term 𝐊).sub dI.1)).getD ([], 0, 0))
          (x := x) (j := Nat.pair x.1 x.2) (by simp [him, hsubD, isAtomB]) hlo hhi hb
        have hf : (some ([Step.compL], 1 + (x.1 - oT), x.2) : Option DImg).filter
            (fun dI => isAtomB (((readDisc0 Cat r.program s k p tm).term 𝐊).sub dI.1)) =
            some ([Step.compL], 1 + (x.1 - oT), x.2) := by
          simp [Option.filter, hsubD, isAtomB]
        simp only [Nat.unpair_pair, him, hf, Option.getD_some] at h
        exact h
      obtain ⟨e', he', hP', hk'⟩ := hent _ hmem rfl rfl
      obtain ⟨e0, he0', hP0, -, hk0⟩ := hund e' he'
      obtain ⟨er, her, hPr, -, hkr⟩ := hroot e0 he0'
      have hkind : er.2.2.2 = (x.1, LetterPart.ext rotOneTag [x.2, 1 + (x.1 - oT), x.2]) := by
        rw [hkr, hk0, hk']; rfl
      have hpath : er.1 ++ er.2.2.1 = Pth ++ (Wp ++ [Step.compL]) := by rw [hPr, hP0, hP']
      have hsubF : compressedSub 𝐜𝐃 Pth = some (𝐅 F) := compressedSub_flatten (FamDiscAt.sub hfam)
      have hbase : compressedBase 𝐜𝐃 (Pth ++ (Wp ++ [Step.compL])) 0 = oG := by
        rw [compressedBase_append_at _ hsubF, compressedBase_append_at _ (EndWrap.sub hw)]
        rfl
      have hval : letterAtEntry 𝐖 𝐜𝐃 extMap er x = some (oG + (1 + (x.1 - oT)), x.2) := by
        unfold letterAtEntry
        rw [hkind]
        simp only
        rw [hpath, hbase, hmap1]
        exact extMapOne_eq
      rw [letterMapD'_eq_of_apart Cat K r leg cands ext extMap hext 𝐜𝐃 hap her hval, Nat.add_assoc]
    have hpass' : ∀ l s t j, passes l s t j → tableCont 𝐖 s (portWordAt 𝐖 s).length j = j - 1 := by
      intro l s t j h; rw [hpass] at h; exact h.2
    have hbo : BandsOne T code act (inPC T P.X 𝐖) (outPC T P.X 𝐖) P.X 𝐖 tm := by
      rw [htmR]
      exact bandsOne_wrapOcc hact kk (occFree_readsAt_stdLegS _ _ i j 0 _) (occFree_readsAt_stdLegS _ _ i j _ _)
    have hsel : ∀ f, selAfterOcc f tm = false := by intro f; rw [htmR]; cases f <;> rfl
    have hTS := TSideSim.copyL (passes := passes) (U := U) (yT := yT) (yD := yD) (lT := lT) hT.posAt hEpos hbo
      (fun x h1 h2 h3 _ => hlm x h1 h2 h3) hsel hpass'
    have hsimG : NodeSimS T code act (inPC T P.X 𝐖) (outPC T P.X 𝐖) P.X 𝐖 passes 𝐌 U (Record.plusD Cat K r) 𝐜𝐃 yT yD
        τ tm (𝐅 (Disc.local (detPort Cat s) (some (.atom rc)) B)) oT oG vbT vbD lT lD := by
      have hclv : (Cat.crossLeft r.program s false [(Cat.flatAddr r.program p, true)]).varKinds = [] := by
        simp [PlusCatalogue.crossLeft, PlusCatalogue.crossLeftRev, PlusCatalogue.crossLeft1,
          PlusCatalogue.crossProgram, PlusCatalogue.idPorts, CExpr.varKinds]
      have hrv : rc.expr.varKinds = tm.varKinds := by
        simp [hrc, readCapPiece, Section14Composite.readPiece, CExpr.varKinds, hclv]
      have hBout : outPC T P.X 𝐖 (flatten Cat r.program (B.term 𝐊)) = wordPerm T.σ (Wr.map P.X.letterOf) := by
        rw [← hag.output]
        show outPC T P.X 𝐖 (.tensor (Cat.idPorts r.program (Section14Composite.leafPorts Cat r.program Wr))
          (flatten Cat r.program (.ident []))) = _
        rw [outPC_tensor, he0.2.1, one_mul, outPC, (rot_idPorts_letters (Cat := Cat) (ws := r.program) _).2,
          pws_leafPorts Wr hWl]
      have hcup' : ∀ C, CupImg 𝐊 C → BendsListed Cat (C.term 𝐊) → (∀ o, runSrc 𝐖 (𝐅 C) o = []) ∧
          ∀ o, (runTgt 𝐖 (𝐅 C) o).length = (C.front 𝐊).length :=
        fun C hC hb => ⟨(hcup C hC hb).1.runSrc, (hcup C hC hb).2⟩
      obtain ⟨hBlen, hBrun⟩ := legs_run hcup' B hcd hdB (oG + leafCount rc.expr)
      refine ⟨?_, ?_, ?_, hTS.bands, hTS.leaves⟩
      · intro j' x hx hu
        exfalso
        have hx2 : x ∈ runSrc 𝐖 (Cat.readsAt r.program (rleg i j) 0 [Cat.colourLetter s false]) oT := by
          have := List.mem_of_getElem? hx
          rw [htmR] at this
          exact this
        obtain ⟨e1, he1, -, h2⟩ := leafLet_runSrc 𝐖 _ oT x.1 (List.mem_map.mpr ⟨x, hx2, rfl⟩)
        have hT' := hT.posAt
        rw [htmR] at hT'
        refine readsAt_colour_notU (K := K) hU (s := s) (by simp) hT'.compL e1 he1 x.1 ?_ hu
        simp only [leafRunLetters, List.map_append, List.mem_append]
        exact h2
      · intro k' x hx hu
        have hxm : x.1 ∈ (runTgt 𝐖 tm oT).map Prod.fst := List.mem_map.mpr ⟨x, List.mem_of_getElem? hx, rfl⟩
        have hLL := leafLet_runTgt 𝐖 tm oT x.1 hxm
        obtain ⟨hlo, hhi⟩ := hLL.range
        have hk' : k' < Wr.length := by rw [← hlenT oT]; exact (List.getElem?_eq_some_iff.mp hx).1
        have ha : ((runTgt 𝐖 tm (oG + 1)).map Prod.fst)[k']? = some (oG + 1 + (x.1.1 - oT), x.1.2) := by
          rw [runTgt_offset 𝐖 tm oT, List.getElem?_map] at hx
          obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hx
          rw [runTgt_offset 𝐖 tm (oG + 1), List.map_map, List.getElem?_map, hy]
          simp only [Function.comp_apply, shiftLB, shiftL, Option.map_some]
          congr 2
          omega
        obtain ⟨z, hz, hwz⟩ := readCap_chain (T := T) (code := code) (act := act) (X := P.X) (yD := yD) hact hpass hq hG'
          (fun k => movesPerm_srcMoves_occFree T code act _ _ P.X 𝐖 hact _ hBo _ _ _ k) hBrun
          (by rw [hBlen, hll, ← hWq]) (by omega) ha
        refine ⟨z, ?_, ?_⟩
        · rw [hτ k' hk', ← List.getElem?_map]
          exact hz
        · rw [hlm x.1 hlo hhi hLL.bound]
          exact hwz
      · subst hl
        show _ = topCL code act (inPC T P.X 𝐖) (outPC T P.X 𝐖) (.comp rc.expr (flatten Cat r.program (B.term 𝐊)))
          ((yD.drop vbD).take (CExpr.varKinds (.comp rc.expr (flatten Cat r.program (B.term 𝐊)))).length) lT
        have tc : ∀ (f g : CExpr P.R.signature) (y : List (Fin d)) (ρ : H),
            topCL code act (inPC T P.X 𝐖) (outPC T P.X 𝐖) (.comp f g) y ρ =
              topCL code act (inPC T P.X 𝐖) (outPC T P.X 𝐖) g (y.drop (nVars f)) ρ *
                act (permTwist (outPC T P.X 𝐖 f) (outPC T P.X 𝐖 g) ρ)
                  (topCL code act (inPC T P.X 𝐖) (outPC T P.X 𝐖) f (y.take (nVars f)) ρ) := fun _ _ _ _ => rfl
        have hro : outPC T P.X 𝐖 rc.expr = wordPerm T.σ (Wr.map P.X.letterOf) := by rw [outPC, hrcO]
        rw [tc, topCL_occFree code act _ _ hact _ hBo, one_mul, hro, hBout,
          show permTwist (wordPerm T.σ (Wr.map P.X.letterOf)) (wordPerm T.σ (Wr.map P.X.letterOf)) lT = 1 by
            simp [permTwist], hone, topCL_readCap hact hone hσc hq hlet]
        simp only [CExpr.varKinds, hBv, List.append_nil, hrv, nVars, List.take_take, min_self]
        rw [hseg]
    have hsF := EndWrap.nodeSimS_L hact hone hcup he0 hw hbF oF hsimG
    refine ⟨hsF.congr_σ_lt fun k' hk => ?_, ?_⟩
    · rw [hlenT] at hk
      exact (hστ k' (by simpa [readDisc0, Disc.front, Body.front] using hk)).symm
    · rw [(EndWrap.letters_L hcupB he0 hw hbF).2]
      show outPC T P.X 𝐖 tm = outPC T P.X 𝐖 (flatten Cat r.program (B.term 𝐊))
      rw [← hag.output]
      show outPC T P.X 𝐖 tm = outPC T P.X 𝐖 (.tensor (Cat.idPorts r.program (Section14Composite.leafPorts Cat r.program Wr))
        (flatten Cat r.program (.ident [])))
      rw [outPC_tensor, he0.2.1, one_mul, outPC, outPC, hout, (rot_idPorts_letters (Cat := Cat) (ws := r.program) _).2,
        pws_leafPorts Wr hWl]

end Readout0

end SymPlGH.Paper.Section14Record
