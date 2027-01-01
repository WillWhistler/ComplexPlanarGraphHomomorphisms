module

public import SymPlGH.Paper.Section14PlusDiscFamilyRegroup
public import SymPlGH.Paper.Section14PlusDiscFamilySplit

/-!
# The symbolic parts of a cup placed at given items (Lemma 14.36)

The cup of the string of a node placed in the front of a disc is pushed into its family (`Disc.insertCup`); on a
symbolic disc the same is done by the lengths of the spelled strings and fronts, a string of legs, or the left or
right part of a pairing, cut by `sSplit` (`sInsertCup`, `sInsertCup_rel`). The blocks of the string of the node are
ports of its nodes (`sCupBlocks`); the symbolic parts of a placing of a cup spell the parts of the node
(`sPlaceCupParts_rel`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Paper.Section14Composite SymPlGH.Record.Direct SymPlGH.NativeOwner

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- The first `n` letters of a symbolic string. -/
def sTakeW (w : List SItem) (n : ℕ) : List SItem := (sSplit (Cat.plusProgram ws) w n).1

/-- A symbolic string past its first `n` letters. -/
def sDropW (w : List SItem) (n : ℕ) : List SItem := (sSplit (Cat.plusProgram ws) w n).2

variable {Cat ws}

theorem spellW_takeW (w : List SItem) (n : ℕ) : spellW Cat ws (sTakeW Cat ws w n) = (spellW Cat ws w).take n :=
  (sSplit_spell w n).1

theorem spellW_dropW (w : List SItem) (n : ℕ) : spellW Cat ws (sDropW Cat ws w n) = (spellW Cat ws w).drop n :=
  (sSplit_spell w n).2

variable (Cat ws)

mutual
/-- **The symbolic cup of `X` placed at the position `n` of the spelled front of a symbolic disc**, pushed into its
family. -/
def sInsertCup : SDisc P → ℕ → List SItem → SDisc P
  | .local p lam b, n, X =>
      if n = 0 then .local p none (.disc (.bend X) (.disc (.local p lam b) .nil))
      else if sFrontLen Cat ws (.local p lam b) ≤ n then .local p none (.disc (.local p lam b) (.disc (.bend X) .nil))
      else .local p lam (sBodyInsertCup b n X)
  | .wrap p Y chi d, n, X =>
      if n = 0 then .local p none (.disc (.bend X) (.disc (.wrap p Y chi d) .nil))
      else if sFrontLen Cat ws (.wrap p Y chi d) ≤ n then
        .local p none (.disc (.wrap p Y chi d) (.disc (.bend X) .nil))
      else .wrap p Y chi (sInsertCup d (n - sWLen Cat ws Y) X)
  | .bend Y, n, X =>
      if n = 0 then .local [] none (.disc (.bend X) (.disc (.bend Y) .nil))
      else if sFrontLen Cat ws (.bend Y) ≤ n then .local [] none (.disc (.bend Y) (.disc (.bend X) .nil))
      else .wrap [] Y (.ident Y) (.bend X)
  | .pairing d L Y R pp, n, X =>
      if n = 0 then .local d.port none (.disc (.bend X) (.disc (.pairing d L Y R pp) .nil))
      else if sFrontLen Cat ws (.pairing d L Y R pp) ≤ n then
        .local d.port none (.disc (.pairing d L Y R pp) (.disc (.bend X) .nil))
      else if n ≤ sWLen Cat ws L then
        .pairing (sInsertCup d n X) (sTakeW Cat ws L n ++ (X ++ sDualW X) ++ sDropW Cat ws L n) Y R pp
      else
        .pairing (sInsertCup d (n + 2 * sWLen Cat ws Y) X) L Y
          (sTakeW Cat ws R (n - sWLen Cat ws L) ++ (X ++ sDualW X) ++ sDropW Cat ws R (n - sWLen Cat ws L)) pp
  | .bendFront q d Y, n, X =>
      if n = 0 then .local q none (.disc (.bend X) (.disc (.bendFront q d Y) .nil))
      else if sFrontLen Cat ws (.bendFront q d Y) ≤ n then
        .local q none (.disc (.bendFront q d Y) (.disc (.bend X) .nil))
      else .bendFront q (sInsertCup d n X) Y

/-- The symbolic cup of `X` placed at the position `n` of the spelled front of a symbolic construction (C1). -/
def sBodyInsertCup : SBody P → ℕ → List SItem → SBody P
  | .nil, _, X => .disc (.bend X) .nil
  | .disc d r, n, X =>
      if n ≤ sFrontLen Cat ws d then .disc (sInsertCup d n X) r
      else .disc d (sBodyInsertCup r (n - sFrontLen Cat ws d) X)
  | .leg w r, n, X =>
      if n < sWLen Cat ws w ∨ (n = sWLen Cat ws w ∧ r.headLeg) then
        .leg (sTakeW Cat ws w n) (.disc (.bend X) (.leg (sDropW Cat ws w n) r))
      else .leg w (sBodyInsertCup r (n - sWLen Cat ws w) X)
end

variable {Cat ws}

theorem optRel_bind_map' {α β γ δ : Type} {R : α → β → Prop} {S : γ → δ → Prop} {a : Option α} {a' : Option β}
    {f : α → Option γ} {g : β → Option δ} (ha : SOptRel R a a') (hfg : ∀ x x', R x x' → SOptRel S (f x) (g x')) :
    SOptRel S (a.bind f) (a'.bind g) := by
  rcases optRel_cases ha with ⟨rfl, rfl⟩ | ⟨x, x', rfl, rfl, hx⟩
  · trivial
  · exact hfg x x' hx

theorem spellW_cupStr (X : List SItem) :
    spellW Cat ws (X ++ sDualW X) = spellW Cat ws X ++ dualStr (plusKinds Cat ws) (spellW Cat ws X) := by
  rw [spellW_append, spellW_dualW, dualStr_eq]

mutual
/-- **The symbolic cup placed in a symbolic disc spells the cup placed in the disc it spells.** -/
theorem sInsertCup_rel : ∀ (d : SDisc P) (d' : Disc Letter (Piece P)), DRel Cat ws d d' → ∀ (n : ℕ) (X : List SItem),
    DRel Cat ws (sInsertCup Cat ws d n X) (d'.insertCup (plusKinds Cat ws) n (spellW Cat ws X))
  | .local p lam b, .local p' lam' b', h, n, X => by
      have hb : BRel Cat ws b b' := by
        cases lam <;> cases lam' <;> first | exact h.2 | exact h.2.2 | exact h.elim
      have hp : spellW Cat ws p = p' := by
        cases lam <;> cases lam' <;> first | exact h.1 | exact h.elim
      rw [sInsertCup, Disc.insertCup, sFrontLen_rel _ _ h]
      split_ifs
      · exact ⟨hp, rfl, h, trivial⟩
      · exact ⟨hp, h, rfl, trivial⟩
      · cases lam <;> cases lam'
        · exact ⟨hp, sBodyInsertCup_rel b b' hb n X⟩
        · exact h.elim
        · exact h.elim
        · exact ⟨hp, h.2.1, sBodyInsertCup_rel b b' hb n X⟩
  | .wrap p Y chi d, .wrap p' Y' chi' d', h, n, X => by
      rw [sInsertCup, Disc.insertCup, sFrontLen_rel _ _ h]
      split_ifs
      · exact ⟨h.1, rfl, h, trivial⟩
      · exact ⟨h.1, h, rfl, trivial⟩
      · refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
        rw [sWLen, h.2.1]
        exact sInsertCup_rel d d' h.2.2.2 _ X
  | .bend Y, .bend Y', h, n, X => by
      rw [sInsertCup, Disc.insertCup, sFrontLen_rel _ _ h]
      split_ifs
      · exact ⟨rfl, rfl, h, trivial⟩
      · exact ⟨rfl, h, rfl, trivial⟩
      · exact ⟨rfl, h, h, rfl⟩
  | .pairing d L Y R pp, .pairing d' L' Y' R' pp', h, n, X => by
      have hp : spellW Cat ws d.port = d'.port := port_rel (spellW_nil Cat ws) h.1
      rw [sInsertCup, Disc.insertCup, sFrontLen_rel _ _ h]
      simp only [sWLen, h.2.1, h.2.2.1]
      split_ifs
      · exact ⟨hp, rfl, h, trivial⟩
      · exact ⟨hp, h, rfl, trivial⟩
      · refine ⟨sInsertCup_rel d d' h.1 n X, ?_, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
        rw [spellW_append, spellW_append, spellW_takeW, spellW_dropW, spellW_cupStr, h.2.1]
      · refine ⟨sInsertCup_rel d d' h.1 _ X, h.2.1, h.2.2.1, ?_, h.2.2.2.2⟩
        rw [spellW_append, spellW_append, spellW_takeW, spellW_dropW, spellW_cupStr, h.2.2.2.1]
  | .bendFront q d Y, .bendFront q' d' Y', h, n, X => by
      rw [sInsertCup, Disc.insertCup, sFrontLen_rel _ _ h]
      split_ifs
      · exact ⟨h.1, rfl, h, trivial⟩
      · exact ⟨h.1, h, rfl, trivial⟩
      · exact ⟨h.1, sInsertCup_rel d d' h.2.1 n X, h.2.2⟩
  | .local _ _ _, .wrap _ _ _ _, h, _, _ => by cases ‹Option _› <;> exact h.elim
  | .local _ _ _, .bend _, h, _, _ => by cases ‹Option _› <;> exact h.elim
  | .local _ _ _, .pairing _ _ _ _ _, h, _, _ => by cases ‹Option _› <;> exact h.elim
  | .local _ _ _, .bendFront _ _ _, h, _, _ => by cases ‹Option _› <;> exact h.elim
  | .wrap _ _ _ _, .local _ _ _, h, _, _ => by cases h
  | .wrap _ _ _ _, .bend _, h, _, _ => h.elim
  | .wrap _ _ _ _, .pairing _ _ _ _ _, h, _, _ => h.elim
  | .wrap _ _ _ _, .bendFront _ _ _, h, _, _ => h.elim
  | .bend _, .local _ _ _, h, _, _ => by cases h
  | .bend _, .wrap _ _ _ _, h, _, _ => h.elim
  | .bend _, .pairing _ _ _ _ _, h, _, _ => h.elim
  | .bend _, .bendFront _ _ _, h, _, _ => h.elim
  | .pairing _ _ _ _ _, .local _ _ _, h, _, _ => by cases h
  | .pairing _ _ _ _ _, .wrap _ _ _ _, h, _, _ => h.elim
  | .pairing _ _ _ _ _, .bend _, h, _, _ => h.elim
  | .pairing _ _ _ _ _, .bendFront _ _ _, h, _, _ => h.elim
  | .bendFront _ _ _, .local _ _ _, h, _, _ => by cases h
  | .bendFront _ _ _, .wrap _ _ _ _, h, _, _ => h.elim
  | .bendFront _ _ _, .bend _, h, _, _ => h.elim
  | .bendFront _ _ _, .pairing _ _ _ _ _, h, _, _ => h.elim

theorem sBodyInsertCup_rel : ∀ (b : SBody P) (b' : Body Letter (Piece P)), BRel Cat ws b b' → ∀ (n : ℕ) (X : List SItem),
    BRel Cat ws (sBodyInsertCup Cat ws b n X) (b'.insertCup (plusKinds Cat ws) n (spellW Cat ws X))
  | .nil, .nil, _, n, X => by rw [sBodyInsertCup, Body.insertCup]; exact ⟨rfl, trivial⟩
  | .disc d r, .disc d' r', h, n, X => by
      rw [sBodyInsertCup, Body.insertCup, sFrontLen_rel d d' h.1]
      split_ifs
      · exact ⟨sInsertCup_rel d d' h.1 n X, h.2⟩
      · exact ⟨h.1, sBodyInsertCup_rel r r' h.2 _ X⟩
  | .leg w r, .leg w' r', h, n, X => by
      rw [sBodyInsertCup, Body.insertCup, headLeg_rel h.2]
      simp only [sWLen, h.1]
      split_ifs
      · refine ⟨?_, rfl, ?_, h.2⟩
        · rw [spellW_takeW, h.1]
        · rw [spellW_dropW, h.1]
      · exact ⟨h.1, sBodyInsertCup_rel r r' h.2 _ X⟩
  | .nil, .disc _ _, h, _, _ => h.elim
  | .nil, .leg _ _, h, _, _ => h.elim
  | .disc _ _, .nil, h, _, _ => h.elim
  | .disc _ _, .leg _ _, h, _, _ => h.elim
  | .leg _ _, .nil, h, _, _ => h.elim
  | .leg _ _, .disc _ _, h, _, _ => h.elim
end

variable (Cat ws)

/-- **The symbolic cups of the blocks of a string placed at the position `n`**, nested. -/
def sInsertCups : SDisc P → ℕ → List (List SItem) → SDisc P
  | Δ, _, [] => Δ
  | Δ, n, X :: Xs => sInsertCups (sInsertCup Cat ws Δ n X) (n + sWLen Cat ws X) Xs

/-- **The symbolic blocks of the string of a node** for a cup placed in a front: the ports of the nodes of the blocks. -/
def sCupBlocks (p : ℕ) (G : List ℕ) : List (List SItem) :=
  (refsCut Cat ws (p + 1) p false (wrapCuts (Cat.flatW (ws.word p)).length 0
    (G ++ G.map ((Cat.flatW (ws.word p)).length + ·)))).map fun r => [sNodePort Cat ws r.1 r.2]

/-- The symbolic local tensor in its port of an identity with a cup placed at `n`. -/
def sPortCup (t : STerm P) (n : ℕ) (X : List SItem) : Option (STerm P) :=
  match t with
  | .ident w => some (.tensor (.ident (sTakeW Cat ws w n))
      (.tensor (.atom ((sKinds (P := P)).cup X)) (.ident (sDropW Cat ws w n))))
  | _ => none

/-- **The symbolic parts of a cup placed at given items.** -/
def sPlaceCupParts (legs : ℕ → Option (List Item × List Item)) (G : List ℕ) (senv : ℕ → SNodeParts P)
    (p a n : ℕ) : SNodeParts P :=
  match (legs a).bind fun la => splitItems ws n la.2 with
  | some c =>
      ⟨(senv a).disc.map fun da => sInsertCups Cat ws da (sWLen Cat ws (Cat.ports ws c.1)) (sCupBlocks Cat ws p G),
        (senv a).disc.map fun da =>
          .disc (sInsertCups Cat ws da (sWLen Cat ws (Cat.ports ws c.1)) (sCupBlocks Cat ws p G)) .nil,
        (senv a).port.bind fun t => sPortCup Cat ws t (sWLen Cat ws (Cat.ports ws c.1)) (sNodeW Cat ws p)⟩
  | none => sNone

variable {Cat ws}

theorem sInsertCups_rel : ∀ (Xs : List (List SItem)) (d : SDisc P) (d' : Disc Letter (Piece P)), DRel Cat ws d d' →
    ∀ n, DRel Cat ws (sInsertCups Cat ws d n Xs) (d'.insertCups (plusKinds Cat ws) n (Xs.map (spellW Cat ws)))
  | [], _, _, h, _ => h
  | X :: Xs, d, d', h, n => by
      rw [sInsertCups, List.map_cons, Disc.insertCups]
      exact sInsertCups_rel Xs _ _ (sInsertCup_rel d d' h n X) _

theorem sCupBlocks_spell (p : ℕ) (G : List ℕ) : (sCupBlocks Cat ws p G).map (spellW Cat ws) = cupBlocks Cat ws p G := by
  unfold sCupBlocks cupBlocks
  rw [List.map_map]
  apply List.map_congr_left
  intro r _
  simp [spellW, spellItem, portWordAt_sNodePort]

theorem sPortCup_rel {t : STerm P} {t' : Term Letter (Piece P)} (h : TermRel (spellW Cat ws) (LocalRep Cat ws) t t')
    (n : ℕ) (X : List SItem) :
    SOptRel (TermRel (spellW Cat ws) (LocalRep Cat ws)) (sPortCup Cat ws t n X) (portCup Cat ws t' n (spellW Cat ws X)) := by
  cases t <;> cases t' <;> first | exact h.elim | exact trivial | skip
  rename_i w w'
  have hw : spellW Cat ws w = w' := h
  exact ⟨show spellW Cat ws (sTakeW Cat ws w n) = _ by rw [spellW_takeW, hw], localRep_cup X,
    show spellW Cat ws (sDropW Cat ws w n) = _ by rw [spellW_dropW, hw]⟩

theorem sPlaceCupParts_rel {senv : ℕ → SNodeParts P} {env : ℕ → NodeParts P} (henv : ∀ j, NPRel Cat ws (senv j) (env j))
    {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {K : RecordKit} {legs : ℕ → Option (List Item × List Item)}
    {G : List ℕ} (i p a n : ℕ) :
    NPRel Cat ws (sPlaceCupParts Cat ws legs G senv p a n) (nodeParts Cat ws leg K legs G env i (.placeCup p a n)) := by
  simp only [sPlaceCupParts, nodeParts]
  rcases ((legs a).bind fun la => splitItems ws n la.2) with _ | c
  · exact ⟨trivial, trivial, trivial⟩
  have hpos : sWLen Cat ws (Cat.ports ws c.1) = (discLetters Cat ws c.1).length := by rw [sWLen, spellW_ports]
  have hX := spellW_nodeW (Cat := Cat) (ws := ws) p
  dsimp only
  rw [hpos]
  rcases optRel_cases (henv a).1 with ⟨h1, h2⟩ | ⟨x, x', h1, h2, hx⟩
  · refine ⟨?_, ?_, ?_⟩
    · simp [h1, h2, SOptRel]
    · simp [h1, h2, SOptRel]
    · exact optRel_bind_map' (henv a).2.2 fun t t' ht => by rw [← hX]; exact sPortCup_rel ht _ _
  have hd := sInsertCups_rel (sCupBlocks Cat ws p G) x x' hx (discLetters Cat ws c.1).length
  rw [sCupBlocks_spell] at hd
  refine ⟨?_, ?_, ?_⟩
  · simp only [h1, h2, Option.map_some]; exact hd
  · simp only [h1, h2, Option.map_some]; exact ⟨hd, trivial⟩
  · exact optRel_bind_map' (henv a).2.2 fun t t' ht => by rw [← hX]; exact sPortCup_rel ht _ _

end SymPlGH.Paper.Section14Record
