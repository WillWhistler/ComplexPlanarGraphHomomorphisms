module

public import SymPlGH.Paper.Section14PlusDiscFamilyNodes

/-!
# The symbolic parts of a regrouping of a front (Lemma 14.36)

Whether a cup can be placed at a position of the front of a disc (`Disc.Placeable`) is decided on a symbolic disc by
the lengths of its spelled strings and fronts (`sPlaceable`, `sPlaceable_rel`); so is whether a cup can be placed at
every gap of a list of items (`sGapsOK`, `sGapsOK_rel`), and the symbolic parts of a composite that regroups a front
spell the parts of the node (`sRegroupParts_rel`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Paper.Section14Composite SymPlGH.Record.Direct SymPlGH.NativeOwner

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

mutual
/-- **A position of the spelled front of a symbolic disc at which a cup can be placed**, decided. -/
def sPlaceable : SDisc P → ℕ → Bool
  | .local p lam b, n => decide (n = 0) || decide (sFrontLen Cat ws (.local p lam b) ≤ n) || sBodyPlaceable b n
  | .wrap p Y chi d, n => decide (n = 0) || decide (sFrontLen Cat ws (.wrap p Y chi d) ≤ n) ||
      (decide (sWLen Cat ws Y ≤ n) && decide (n ≤ sWLen Cat ws Y + sFrontLen Cat ws d) &&
        sPlaceable d (n - sWLen Cat ws Y))
  | .bend Y, n => decide (n = 0) || decide (sFrontLen Cat ws (.bend Y) ≤ n) || decide (n = sWLen Cat ws Y)
  | .pairing d L Y R pp, n => decide (n = 0) || decide (sFrontLen Cat ws (.pairing d L Y R pp) ≤ n) ||
      (decide (n ≤ sWLen Cat ws L) && sPlaceable d n) ||
      (decide (sWLen Cat ws L < n) && sPlaceable d (n + 2 * sWLen Cat ws Y))
  | .bendFront q d Y, n => decide (n = 0) || decide (sFrontLen Cat ws (.bendFront q d Y) ≤ n) ||
      (decide (n ≤ sFrontLen Cat ws d) && sPlaceable d n)

/-- A position of the spelled front of a symbolic construction (C1) at which a cup can be placed, decided. -/
def sBodyPlaceable : SBody P → ℕ → Bool
  | .nil, _ => true
  | .disc d r, n => (decide (n ≤ sFrontLen Cat ws d) && sPlaceable d n) ||
      (decide (sFrontLen Cat ws d < n) && sBodyPlaceable r (n - sFrontLen Cat ws d))
  | .leg w r, n => decide (n < sWLen Cat ws w) || (decide (n = sWLen Cat ws w) && r.headLeg) ||
      (!(decide (n < sWLen Cat ws w) || (decide (n = sWLen Cat ws w) && r.headLeg)) &&
        sBodyPlaceable r (n - sWLen Cat ws w))
end

variable {Cat ws}

theorem headLeg_rel {b : SBody P} {b' : Body Letter (Piece P)} (h : BRel Cat ws b b') : b.headLeg = b'.headLeg := by
  cases b <;> cases b' <;> first | rfl | exact h.elim

mutual
/-- **The decision of a placeable position on a symbolic disc is the placeable position of the disc it spells.** -/
theorem sPlaceable_rel : ∀ (d : SDisc P) (d' : Disc Letter (Piece P)), DRel Cat ws d d' → ∀ n,
    (sPlaceable Cat ws d n = true ↔ d'.Placeable (plusKinds Cat ws) n)
  | .local p lam b, .local p' lam' b', h, n => by
      have hb : BRel Cat ws b b' := by
        cases lam <;> cases lam' <;> first | exact h.2 | exact h.2.2 | exact h.elim
      have hf := sFrontLen_rel _ _ h
      rw [sPlaceable, Disc.Placeable, hf]
      simp [sBodyPlaceable_rel b b' hb n, or_assoc]
  | .wrap p Y chi d, .wrap p' Y' chi' d', h, n => by
      have hf := sFrontLen_rel _ _ h
      rw [sPlaceable, Disc.Placeable, hf, sFrontLen_rel d d' h.2.2.2]
      simp [sWLen, h.2.1, sPlaceable_rel d d' h.2.2.2, or_assoc, and_assoc]
  | .bend Y, .bend Y', h, n => by
      have hf := sFrontLen_rel _ _ h
      rw [sPlaceable, Disc.Placeable, hf]
      simp [sWLen, show spellW Cat ws Y = Y' from h, or_assoc]
  | .pairing d L Y R pp, .pairing d' L' Y' R' pp', h, n => by
      have hf := sFrontLen_rel _ _ h
      rw [sPlaceable, Disc.Placeable, hf]
      simp [sWLen, h.2.1, h.2.2.1, sPlaceable_rel d d' h.1, or_assoc]
  | .bendFront q d Y, .bendFront q' d' Y', h, n => by
      have hf := sFrontLen_rel _ _ h
      rw [sPlaceable, Disc.Placeable, hf, sFrontLen_rel d d' h.2.1]
      simp [sPlaceable_rel d d' h.2.1, or_assoc]
  | .local _ _ _, .wrap _ _ _ _, h, _ => by cases ‹Option _› <;> exact h.elim
  | .local _ _ _, .bend _, h, _ => by cases ‹Option _› <;> exact h.elim
  | .local _ _ _, .pairing _ _ _ _ _, h, _ => by cases ‹Option _› <;> exact h.elim
  | .local _ _ _, .bendFront _ _ _, h, _ => by cases ‹Option _› <;> exact h.elim
  | .wrap _ _ _ _, .local _ _ _, h, _ => by cases h
  | .wrap _ _ _ _, .bend _, h, _ => h.elim
  | .wrap _ _ _ _, .pairing _ _ _ _ _, h, _ => h.elim
  | .wrap _ _ _ _, .bendFront _ _ _, h, _ => h.elim
  | .bend _, .local _ _ _, h, _ => by cases h
  | .bend _, .wrap _ _ _ _, h, _ => h.elim
  | .bend _, .pairing _ _ _ _ _, h, _ => h.elim
  | .bend _, .bendFront _ _ _, h, _ => h.elim
  | .pairing _ _ _ _ _, .local _ _ _, h, _ => by cases h
  | .pairing _ _ _ _ _, .wrap _ _ _ _, h, _ => h.elim
  | .pairing _ _ _ _ _, .bend _, h, _ => h.elim
  | .pairing _ _ _ _ _, .bendFront _ _ _, h, _ => h.elim
  | .bendFront _ _ _, .local _ _ _, h, _ => by cases h
  | .bendFront _ _ _, .wrap _ _ _ _, h, _ => h.elim
  | .bendFront _ _ _, .bend _, h, _ => h.elim
  | .bendFront _ _ _, .pairing _ _ _ _ _, h, _ => h.elim

theorem sBodyPlaceable_rel : ∀ (b : SBody P) (b' : Body Letter (Piece P)), BRel Cat ws b b' → ∀ n,
    (sBodyPlaceable Cat ws b n = true ↔ b'.Placeable (plusKinds Cat ws) n)
  | .nil, .nil, _, n => by simp [sBodyPlaceable, Body.Placeable]
  | .disc d r, .disc d' r', h, n => by
      rw [sBodyPlaceable, Body.Placeable, ← sFrontLen_rel d d' h.1]
      simp [sPlaceable_rel d d' h.1, sBodyPlaceable_rel r r' h.2]
  | .leg w r, .leg w' r', h, n => by
      rw [sBodyPlaceable, Body.Placeable, headLeg_rel h.2]
      simp only [sWLen, h.1, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
        Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not, sBodyPlaceable_rel r r' h.2]
      by_cases h1 : n < w'.length <;> by_cases h2 : n = w'.length <;> cases r'.headLeg <;> simp_all
  | .nil, .disc _ _, h, _ => h.elim
  | .nil, .leg _ _, h, _ => h.elim
  | .disc _ _, .nil, h, _ => h.elim
  | .disc _ _, .leg _ _, h, _ => h.elim
  | .leg _ _, .nil, h, _ => h.elim
  | .leg _ _, .disc _ _, h, _ => h.elim
end

variable (Cat ws)

/-- **A cup can be placed in the spelled front of a symbolic disc at every gap of a list of items**, decided. -/
def sGapsOK (Δ : SDisc P) (T : List Item) : Bool :=
  (List.range (T.length + 1)).all fun k => sPlaceable Cat ws Δ (sWLen Cat ws (Cat.ports ws (T.take k)))

/-- **The symbolic parts of a disc followed by a regrouping of its front.** -/
def sRegroupParts (na nb : SNodeParts P) (T : Option (List Item)) : SNodeParts P :=
  match na.disc, nb.port, T with
  | some Δ, some t, some T => if t.atoms = 0 ∧ sGapsOK Cat ws Δ T = true then sDiscParts Δ else sCompParts na nb
  | _, _, _ => sCompParts na nb

variable {Cat ws}

theorem sGapsOK_rel {Δ : SDisc P} {Δ' : Disc Letter (Piece P)} (h : DRel Cat ws Δ Δ') (T : List Item) :
    sGapsOK Cat ws Δ T = true ↔ GapsOK Cat ws Δ' T := by
  rw [sGapsOK, List.all_eq_true, GapsOK]
  constructor
  · rintro hall c₁ c₂ rfl
    have := hall c₁.length (List.mem_range.mpr (by simp))
    rw [List.take_left, sPlaceable_rel _ _ h, sWLen, spellW_ports] at this
    exact this
  · intro hg k hk
    have hk' : k ≤ T.length := by simpa [Nat.lt_succ_iff] using hk
    rw [sPlaceable_rel _ _ h, sWLen, spellW_ports]
    exact hg (T.take k) (T.drop k) (List.take_append_drop k T).symm

theorem sRegroupParts_rel {na nb : SNodeParts P} {na' nb' : NodeParts P} (ha : NPRel Cat ws na na')
    (hb : NPRel Cat ws nb nb') (T : Option (List Item)) :
    NPRel Cat ws (sRegroupParts Cat ws na nb T) (regroupParts Cat ws na' nb' T) := by
  have hc := sCompParts_rel ha hb
  unfold sRegroupParts regroupParts
  rcases optRel_cases ha.1 with ⟨h1, h2⟩ | ⟨x, x', h1, h2, hx⟩
  · rw [h1, h2]; exact hc
  rcases optRel_cases hb.2.2 with ⟨h3, h4⟩ | ⟨t, t', h3, h4, ht⟩
  · rw [h1, h2, h3, h4]; exact hc
  rw [h1, h2, h3, h4]
  rcases T with _ | T
  · exact hc
  simp only
  rw [atoms_rel ht]
  split_ifs with h5 h6 h6
  · exact sDiscParts_rel hx
  · exact (h6 ⟨h5.1, (sGapsOK_rel hx T).1 h5.2⟩).elim
  · exact (h5 ⟨h6.1, (sGapsOK_rel hx T).2 h6.2⟩).elim
  · exact hc

theorem sMcompParts_rel {senv : ℕ → SNodeParts P} {env : ℕ → NodeParts P} (henv : ∀ j, NPRel Cat ws (senv j) (env j))
    {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {K : RecordKit} {legs : ℕ → Option (List Item × List Item)}
    {G : List ℕ} (i a b : ℕ) :
    NPRel Cat ws (sRegroupParts Cat ws (senv a) (senv b) ((legs b).map Prod.snd))
      (nodeParts Cat ws leg K legs G env i (.mcomp a b)) :=
  sRegroupParts_rel (henv a) (henv b) _

end SymPlGH.Paper.Section14Record
