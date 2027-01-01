module

public import SymPlGH.Paper.Section14PlusC1CupComp
public import SymPlGH.Paper.Section14PlusC1CupRowsEnt
public import SymPlGH.Paper.Section14PlusDiscLetterMapLeafSim

/-!
# The letter of `D⁺` of a cup leaf of a local tensor, from the rows of the root (Lemma 14.36)

For a position `p` of a disc of the family with a local tensor `Λ'` and a leaf `jloc` of the written-out `Λ'`, the
rows of the root at a path into the local tensor at `p` with their first leaf at most `jloc` are the candidates
(`cupCand`); the one with the largest first leaf (`cupBest`) gives the letter of `D⁺` (`cupLook`). At a cup leaf of a cup
of a string in `Λ'`, this letter is a letter of a cup of `D⁺` of a node of the program, with the letter of the string
there, and the letter map of `D⁺` takes it to the leaf `jloc` of `Λ'` in the written-out disc of the root
(`cupLook_spec`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations

/-- **A candidate row** for the leaf `jloc` of the local tensor at the position `p`: a path into that local tensor,
with its first leaf at most `jloc`. -/
def cupCand (p : List Step) (jloc : ℕ) (c : CupRow) : Bool :=
  decide (c.1 = p ++ Step.compL :: c.1.drop (p.length + 1)) && decide (p.length + 1 + c.2.1 = c.1.length) &&
    decide (c.2.2.2.1 ≤ jloc)

/-- **The row with the largest first leaf.** -/
def cupBest : List CupRow → Option CupRow
  | [] => none
  | c :: cs => match cupBest cs with
    | none => some c
    | some d => if d.2.2.2.1 ≤ c.2.2.2.1 then some c else some d

/-- **The letter of `D⁺` at the leaf `jloc` of the local tensor at the position `p`**, from rows. -/
def cupLook (rows : List CupRow) (p : List Step) (jloc : ℕ) : ℕ × ℕ :=
  match cupBest (rows.filter (cupCand p jloc)) with
  | some c => cupLetter c ((jloc - c.2.2.2.1) / 2)
  | none => (0, 0)

theorem cupBest_isSome : ∀ {cs : List CupRow}, cs ≠ [] → (cupBest cs).isSome
  | [], h => absurd rfl h
  | c :: cs, _ => by
      simp only [cupBest]
      split
      · rfl
      · split <;> rfl

theorem cupBest_spec : ∀ {cs : List CupRow} {c : CupRow}, cupBest cs = some c →
    c ∈ cs ∧ ∀ d ∈ cs, d.2.2.2.1 ≤ c.2.2.2.1
  | [], _, h => by simp [cupBest] at h
  | c₀ :: cs, c, h => by
      simp only [cupBest] at h
      rcases hb : cupBest cs with _ | d
      · rw [hb] at h
        simp only [Option.some.injEq] at h
        subst h
        refine ⟨List.mem_cons_self, fun d hd => ?_⟩
        rcases List.mem_cons.mp hd with rfl | hd
        · exact le_rfl
        · have := cupBest_isSome (cs := cs) (by rintro rfl; cases hd)
          rw [hb] at this; cases this
      · rw [hb] at h
        obtain ⟨h1, h2⟩ := cupBest_spec hb
        dsimp only at h
        split_ifs at h with hle
        · simp only [Option.some.injEq] at h
          subst h
          exact ⟨List.mem_cons_self, fun e he => (List.mem_cons.mp he).elim (fun h => h ▸ le_rfl)
            (fun he => (h2 e he).trans hle)⟩
        · simp only [Option.some.injEq] at h
          subst h
          exact ⟨List.mem_cons_of_mem _ h1, fun e he => (List.mem_cons.mp he).elim (fun h => h ▸ by omega)
            (fun he => h2 e he)⟩

section Atom

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

/-- **The part at a path and its first leaf are one.** -/
theorem AtomOff.unique {t : Term Letter (Piece P)} {s : List Step} {a₁ a₂ : Piece P} {o₁ o₂ : ℕ}
    (h₁ : AtomOff Cat ws t s a₁ o₁) (h₂ : AtomOff Cat ws t s a₂ o₂) : a₁ = a₂ ∧ o₁ = o₂ := by
  induction h₁ generalizing a₂ o₂ with
  | atom => cases h₂; exact ⟨rfl, rfl⟩
  | compL _ ih => cases h₂ with | compL h => exact ih h
  | compR _ ih => cases h₂ with | compR h => obtain ⟨e1, e2⟩ := ih h; exact ⟨e1, by rw [e2]⟩
  | tensL _ ih => cases h₂ with | tensL h => exact ih h
  | tensR _ ih => cases h₂ with | tensR h => obtain ⟨e1, e2⟩ := ih h; exact ⟨e1, by rw [e2]⟩

end Atom

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (cands : Bool → List Letter)

variable {Cat r} in
theorem cup_piece_inj {X Y : Word} (h : (plusKinds Cat r.program).cup X = (plusKinds Cat r.program).cup Y) : X = Y := by
  simp only [plusKinds, Piece.mk.injEq] at h
  obtain ⟨-, -, -, h⟩ := h
  have hl := congrArg List.length h
  simp only [List.length_append, WordNode.dualWord, List.length_map, List.length_reverse] at hl
  exact (List.append_inj h (by omega)).1

set_option maxHeartbeats 1600000 in
/-- **The letter of `D⁺` of a cup leaf of a local tensor of the family of the root**: a letter of a cup of `D⁺` of a node
of the program, with the letter of the string of the cup there, taken by the letter map of `D⁺` to the leaf of the
cup leaf in the written-out disc of the root. -/
theorem cupLook_spec
    (hcupW : ∀ (i p : ℕ), (r.exprs[i]? = some (ENode.cup p) ∨ ∃ a n, r.exprs[i]? = some (ENode.placeCup p a n)) →
      p < r.program.length)
    (hshape : ExprsTgtShape r.exprs) (hw : WrapNodeAt Cat K r r.rootNode 0)
    {Δ : Disc Letter (Piece P)} (hΔ : (Record.partsAt' Cat leg cands K r r.rootNode).disc = some Δ)
    {extMap : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ)} {extCov : ℕ → ℕ → List ℕ → ℕ × ℕ → Prop}
    (hext : ∀ base o tag args x y, extMap base o tag args x = some y → extCov o tag args x)
    (hap : (Record.letterEs' Cat K r leg cands (Record.c1Ext Cat K r leg cands) r.rootNode 0).1.Pairwise
      (CoverApart extCov))
    {u : Word} {l : Term Letter (Piece P)} {b : Body Letter (Piece P)} {p : List Step}
    (hf : (Disc.local u (some l) b, p) ∈ Δ.family)
    {X : Word} {o' j jloc : ℕ} (hX : ((plusKinds Cat r.program).cup X, o') ∈ atomsAt Cat r.program l 0)
    {a : Letter} (ha : X[j]? = some a) (hj : jloc = o' + 2 * j) :
    Record.letterMapD' Cat K r leg cands (Record.c1Ext Cat K r leg cands) extMap
        (flatten Cat r.program (Δ.term (plusKinds Cat r.program)))
        (cupLook (Record.cupRows Cat K r leg cands r.rootNode 0).1 p jloc) =
      (compressedBase (flatten Cat r.program (Δ.term (plusKinds Cat r.program))) (p ++ [Step.compL]) 0 + jloc, 0) ∧
    ∃ p', ((cupLook (Record.cupRows Cat K r leg cands r.rootNode 0).1 p jloc).1,
        CExpr.cup (Cat.flatAddr r.program p', false)) ∈ leavesFrom (Record.plusD Cat K r) 0 ∧
      (portWordAt (Cat.plusProgram r.program) (Cat.flatAddr r.program p', false))[
        (cupLook (Record.cupRows Cat K r leg cands r.rootNode 0).1 p jloc).2]? = some a := by
  set rows := (Record.cupRows Cat K r leg cands r.rootNode 0).1 with hrows
  obtain ⟨-, s, hs⟩ := AtomOff.of_mem_atomsAt hX
  simp only [Nat.sub_zero] at hs
  have hL := LamIn.of_family Δ hf s
  obtain ⟨c0, hc0, h01, h02, h03⟩ := (Record.cupRows_complete (Cat := Cat) (K := K) (r := r) (leg := leg) (cands := cands) hshape r.rootNode 0).1 Δ hΔ _ _ _ X o'
    hL hs
  have hjX : j < X.length := (List.getElem?_eq_some_iff.mp ha).1
  have hcand0 : cupCand p jloc c0 = true := by
    simp only [cupCand, h01, h02, h03, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨?_, by simp; omega⟩, by omega⟩
    simp
  have hne : rows.filter (cupCand p jloc) ≠ [] := fun h => by
    have := List.mem_filter.mpr ⟨hc0, hcand0⟩; rw [h] at this; cases this
  obtain ⟨c, hcb⟩ := Option.isSome_iff_exists.mp (cupBest_isSome hne)
  obtain ⟨hcf, hcmax⟩ := cupBest_spec hcb
  obtain ⟨hcr, hcc⟩ := List.mem_filter.mp hcf
  have hle0 := hcmax c0 (List.mem_filter.mpr ⟨hc0, hcand0⟩)
  rw [h03] at hle0
  simp only [cupCand, Bool.and_eq_true, decide_eq_true_eq] at hcc
  obtain ⟨⟨hc1, hc2⟩, hc3⟩ := hcc
  have hlook : cupLook rows p jloc = cupLetter c ((jloc - c.2.2.2.1) / 2) := by simp only [cupLook, hcb]
  obtain ⟨lc, Xc, sc, hsc, hLc, hAc, hRT⟩ :=
    (Record.cupRows_sound Cat K r leg cands hcupW hshape r.rootNode 0 hw).1 Δ hΔ c hcr
  obtain ⟨pre, hpre1, hpre2⟩ := LamIn.split (K := plusKinds Cat r.program) hLc
  obtain ⟨pre', hpre1', hpre2'⟩ := LamIn.split (K := plusKinds Cat r.program) hL
  have ep' : pre' = p := (List.append_cancel_right hpre1').symm
  subst pre'
  have ep : pre = p := by
    have hl1 : pre.length = p.length := by
      have := congrArg List.length hpre1; simp at this; omega
    have := hc1.symm.trans hpre1
    exact (List.append_inj this hl1.symm).1.symm
  subst pre
  have elc : lc = l := by rw [hpre2] at hpre2'; exact Option.some.inj hpre2'
  subst elc
  have hsc' : sc = s := by
    by_contra hne'
    have hlc := leafCount_pos ((plusKinds Cat r.program).cup Xc).expr
    have hXlen : 2 * j + 1 ≤ leafCount ((plusKinds Cat r.program).cup X).expr := by
      cases X with
      | nil => simp at hjX
      | cons x xs =>
          simp only [plusKinds, leafPorts, List.map_cons]
          rw [cupGroup_count]
          simp at hjX ⊢; omega
    rcases AtomOff.apart hAc hs hne' with h | h <;> omega
  subst hsc'
  obtain ⟨ePiece, eoff⟩ := AtomOff.unique hAc hs
  have eX := cup_piece_inj ePiece
  subst eX
  have hg : (jloc - c.2.2.2.1) / 2 = j := by omega
  rw [hlook, hg]
  obtain ⟨hcov, hT⟩ := hRT
  obtain ⟨w, bb, hleaf, hword, ⟨p', hsrc⟩⟩ := hT j hjX
  obtain ⟨hpart, e, he, he1, he2⟩ := (Record.cupRows_ent Cat K r leg cands r.rootNode 0).1 c hcr
  have hB : compressedBase (flatten Cat r.program (Δ.term (plusKinds Cat r.program))) (e.1 ++ e.2.2.1) 0 =
      compressedBase (flatten Cat r.program (Δ.term (plusKinds Cat r.program))) (p ++ [Step.compL]) 0 +
        c.2.2.2.1 := by
    rw [he1, hpre1, show p ++ Step.compL :: sc = (p ++ [Step.compL]) ++ sc by simp,
      compressedBase_append_of _ _ _ _ _ (compressedSub_flatten hpre2), hAc.base]
  refine ⟨?_, p', ?_, ?_⟩
  · obtain ⟨pos, w', q, oT, part⟩ := e
    simp only at he2 he1 hB
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he2
    unfold cupLetter
    generalize hcp : c.2.2.2.2 = cp at hcov hpart he ⊢
    cases cp with
    | cup len st =>
        obtain ⟨hl, rfl⟩ := hcov
        rw [letterMapD'_cup_apart hext hap he hB (by omega) (by omega)]
        simp; omega
    | cups ls =>
        rw [letterMapD'_cups_apart hext hap he hB (hcov j hjX)]
        simp; omega
    | _ => simp [cupPartB] at hpart
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hsrc; exact hleaf
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hsrc; rw [hword, ha]

end SymPlGH.Paper.Section14Composite
