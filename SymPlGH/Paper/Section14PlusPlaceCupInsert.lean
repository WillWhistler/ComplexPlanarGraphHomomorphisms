module

public import SymPlGH.Paper.Section14PlusPlaceCupLaws2

/-!
# A cup placed in a front moves out of the disc (proof of Lemma 14.36, with Lemma 14.43)

The disc with the cup pushed into its family (`Disc.insertCup`) codes into the disc followed by the cup placed in its
front (`Disc.codesTo_insertCup`), as `Disc.term_insertCup` reads the same identity on the terms; the keys are those
of the disc, since a cup has no variable (`Disc.plusVarCount_insertCup`), and the parts stay typed
(`Disc.piecesTyped_insertCup`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite SymPlGH.Evaluation.Odd.Record

attribute [local instance] Classical.propDecidable

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) {d : ℕ} {Dt : PTData P.R.signature d}
  {X : CompressedExpansion P.R.signature}

/-! ## Typed parts -/

theorem piecesTyped_comp {f g : Term Letter (Section14Composite.Piece P)} (hf : PiecesTyped Cat ws X f)
    (hg : PiecesTyped Cat ws X g) : PiecesTyped Cat ws X (.comp f g) :=
  ⟨fun a ha => (List.mem_append.mp ha).elim (hf.1 a) (hg.1 a),
    fun w hw => (List.mem_append.mp hw).elim (hf.2 w) (hg.2 w)⟩

theorem piecesTyped_tensor {f g : Term Letter (Section14Composite.Piece P)} (hf : PiecesTyped Cat ws X f)
    (hg : PiecesTyped Cat ws X g) : PiecesTyped Cat ws X (.tensor f g) :=
  ⟨fun a ha => (List.mem_append.mp ha).elim (hf.1 a) (hg.1 a),
    fun w hw => (List.mem_append.mp hw).elim (hf.2 w) (hg.2 w)⟩

theorem piecesTyped_ident {w : Word} (h : Cat.Listed w) : PiecesTyped Cat ws X (.ident w) :=
  ⟨fun a ha => by simp [Term.parts] at ha, fun w' hw => by simp [Term.idents] at hw; rw [hw]; exact h⟩

/-- **The cup of a listed string whose dual is listed is a typed part.** -/
theorem piecesTyped_cup {Xw : Word} (hX : Cat.Listed Xw) (hX' : Cat.Listed (WordNode.dualWord Xw)) :
    PiecesTyped Cat ws X (.atom ((plusKinds Cat ws).cup Xw)) := by
  refine ⟨fun a ha => ?_, fun w hw => by simp [Term.idents] at hw⟩
  simp only [Term.parts, List.mem_singleton] at ha
  subst ha
  refine ⟨fun b hb => by simp [plusKinds] at hb, ?_, fun u v e ps he => ?_⟩
  · show Cat.Listed (Xw ++ WordNode.dualWord Xw)
    exact listedAppend Cat hX hX'
  · have h := cupPorts_words Cat ws _ he
    rw [pws_leafPorts Xw hX] at h
    exact ⟨h.1, h.2⟩

theorem piecesTyped_atom_mem {t : Term Letter (Section14Composite.Piece P)} (h : PiecesTyped Cat ws X t)
    {a : Section14Composite.Piece P} (ha : a ∈ t.parts) : PiecesTyped Cat ws X (.atom a) :=
  ⟨fun b hb => by simp only [Term.parts, List.mem_singleton] at hb; subst hb; exact h.1 _ ha,
    fun w hw => by simp [Term.idents] at hw⟩

theorem piecesTyped_ident_mem {t : Term Letter (Section14Composite.Piece P)} (h : PiecesTyped Cat ws X t)
    {w : Word} (hw : w ∈ t.idents) : PiecesTyped Cat ws X (.ident w) :=
  piecesTyped_ident Cat ws (h.2 w hw)

/-! ## The keys do not change -/

@[simp] theorem plusVarCount_flatten_cup (Xw : Word) :
    plusVarCount (flatten Cat ws (.atom ((plusKinds Cat ws).cup Xw))) = 0 :=
  plusVarCount_cupPorts Cat ws _

@[simp] theorem plusVarCount_flatten_ident (w : Word) : plusVarCount (flatten Cat ws (.ident w)) = 0 :=
  plusVarCount_idPorts Cat ws _

@[simp] theorem plusVarCount_flatten_comp (f g : Term Letter (Section14Composite.Piece P)) :
    plusVarCount (flatten Cat ws (.comp f g)) = plusVarCount (flatten Cat ws f) + plusVarCount (flatten Cat ws g) := rfl

@[simp] theorem plusVarCount_flatten_tensor (f g : Term Letter (Section14Composite.Piece P)) :
    plusVarCount (flatten Cat ws (.tensor f g)) = plusVarCount (flatten Cat ws f) + plusVarCount (flatten Cat ws g) := rfl

mutual
/-- **A cup pushed into the family of a disc adds no variable.** -/
theorem Disc.plusVarCount_insertCup (Xw : Word) : ∀ (Δ : Disc Letter (Section14Composite.Piece P)) (n : ℕ),
    plusVarCount (flatten Cat ws ((Δ.insertCup (plusKinds Cat ws) n Xw).term (plusKinds Cat ws))) =
      plusVarCount (flatten Cat ws (Δ.term (plusKinds Cat ws)))
  | .local p lam b, n => by
      unfold Disc.insertCup
      split_ifs
      · simp [Disc.term, Body.term]
      · simp [Disc.term, Body.term]
      · cases lam <;> simp [Disc.term, Body.plusVarCount_insertCup Xw b n]
  | .wrap p Y chi d, n => by
      unfold Disc.insertCup
      split_ifs
      · simp [Disc.term, Body.term]
      · simp [Disc.term, Body.term]
      · simp [Disc.term, Disc.plusVarCount_insertCup Xw d]
  | .bend Y, n => by
      unfold Disc.insertCup
      split_ifs <;> simp [Disc.term, Body.term]
  | .pairing d L Y R pp, n => by
      unfold Disc.insertCup
      split_ifs
      · simp [Disc.term, Body.term]
      · simp [Disc.term, Body.term]
      · simp [Disc.term, Disc.plusVarCount_insertCup Xw d]
      · simp [Disc.term, Disc.plusVarCount_insertCup Xw d]
  | .bendFront q d Y, n => by
      unfold Disc.insertCup
      split_ifs
      · simp [Disc.term, Body.term]
      · simp [Disc.term, Body.term]
      · simp [Disc.term, Disc.plusVarCount_insertCup Xw d]

/-- **A cup pushed into a construction (C1) adds no variable.** -/
theorem Body.plusVarCount_insertCup (Xw : Word) : ∀ (b : Body Letter (Section14Composite.Piece P)) (n : ℕ),
    plusVarCount (flatten Cat ws ((b.insertCup (plusKinds Cat ws) n Xw).term (plusKinds Cat ws))) =
      plusVarCount (flatten Cat ws (b.term (plusKinds Cat ws)))
  | .nil, n => by simp [Body.insertCup, Body.term, Disc.term]
  | .disc d r, n => by
      unfold Body.insertCup
      split_ifs
      · simp [Body.term, Disc.plusVarCount_insertCup Xw d]
      · simp [Body.term, Body.plusVarCount_insertCup Xw r]
  | .leg w r, n => by
      unfold Body.insertCup
      split_ifs
      · simp [Body.term, Disc.term]
      · simp [Body.term, Body.plusVarCount_insertCup Xw r]
end

/-! ## The parts stay typed -/

theorem listed_of_cup_piece {Y : Word} (h : PiecesTyped Cat ws X (.atom ((plusKinds Cat ws).cup Y))) :
    Cat.Listed Y ∧ Cat.Listed (dualStr (plusKinds Cat ws) Y) := by
  have ht : Cat.Listed (Y ++ WordNode.dualWord Y) := (h.1 ((plusKinds Cat ws).cup Y) (by simp [Term.parts])).2.1
  rw [dualStr_eq]
  exact ⟨fun a ha => ht a (List.mem_append_left _ ha), fun a ha => ht a (List.mem_append_right _ ha)⟩

mutual
/-- **The parts of a disc with a cup pushed into its family stay typed.** -/
theorem Disc.piecesTyped_insertCup (Xw : Word) (hX : Cat.Listed Xw) (hX' : Cat.Listed (WordNode.dualWord Xw)) :
    ∀ (Δ : Disc Letter (Section14Composite.Piece P)) (n : ℕ), PiecesTyped Cat ws X (Δ.term (plusKinds Cat ws)) →
      PiecesTyped Cat ws X ((Δ.insertCup (plusKinds Cat ws) n Xw).term (plusKinds Cat ws))
  | Δ, n, h => by
      have start : PiecesTyped Cat ws X (Disc.term (plusKinds Cat ws)
          (.local Δ.port none (.disc (.bend Xw) (.disc Δ .nil)))) :=
        piecesTyped_tensor Cat ws (piecesTyped_cup Cat ws hX hX')
          (piecesTyped_tensor Cat ws h (piecesTyped_ident Cat ws (listedNil Cat)))
      have fin : PiecesTyped Cat ws X (Disc.term (plusKinds Cat ws)
          (.local Δ.port none (.disc Δ (.disc (.bend Xw) .nil)))) :=
        piecesTyped_tensor Cat ws h (piecesTyped_tensor Cat ws (piecesTyped_cup Cat ws hX hX')
          (piecesTyped_ident Cat ws (listedNil Cat)))
      match Δ, h with
      | .local p lam b, h =>
          unfold Disc.insertCup
          split_ifs
          · exact start
          · exact fin
          · cases lam with
            | none => exact Body.piecesTyped_insertCup Xw hX hX' b n h
            | some l => exact piecesTyped_comp Cat ws h.comp_left (Body.piecesTyped_insertCup Xw hX hX' b n h.comp_right)
      | .wrap p Y chi d, h =>
          unfold Disc.insertCup
          split_ifs
          · exact start
          · exact fin
          · exact piecesTyped_comp Cat ws h.comp_left (piecesTyped_comp Cat ws h.comp_right.comp_left
              (piecesTyped_tensor Cat ws h.comp_right.comp_right.tensor_left
                (piecesTyped_tensor Cat ws (Disc.piecesTyped_insertCup Xw hX hX' d _
                  h.comp_right.comp_right.tensor_right.tensor_left) h.comp_right.comp_right.tensor_right.tensor_right)))
      | .bend Y, h =>
          unfold Disc.insertCup
          split_ifs
          · exact start
          · exact fin
          · obtain ⟨hY, hdY⟩ := listed_of_cup_piece Cat ws h
            exact piecesTyped_comp Cat ws (piecesTyped_tensor Cat ws (piecesTyped_ident Cat ws (listedNil Cat)) h)
              (piecesTyped_comp Cat ws (piecesTyped_tensor Cat ws (piecesTyped_ident Cat ws hY)
                (piecesTyped_ident Cat ws hdY)) (piecesTyped_tensor Cat ws (piecesTyped_ident Cat ws hY)
                  (piecesTyped_tensor Cat ws (piecesTyped_cup Cat ws hX hX') (piecesTyped_ident Cat ws hdY))))
      | .pairing d L Y R pp, h =>
          have hL : Cat.Listed L := h.2 L (by simp [Disc.term, Term.idents])
          have hR : Cat.Listed R := h.2 R (by simp [Disc.term, Term.idents])
          have hXX : Cat.Listed (Xw ++ dualStr (plusKinds Cat ws) Xw) := by
            rw [dualStr_eq]; exact listedAppend Cat hX hX'
          unfold Disc.insertCup
          split_ifs
          · exact start
          · exact fin
          · exact piecesTyped_comp Cat ws (Disc.piecesTyped_insertCup Xw hX hX' d _ h.comp_left)
              (piecesTyped_tensor Cat ws (piecesTyped_ident Cat ws (listedAppend Cat (listedAppend Cat
                (listedTake Cat hL _) hXX) (listedDrop Cat hL _))) h.comp_right.tensor_right)
          · exact piecesTyped_comp Cat ws (Disc.piecesTyped_insertCup Xw hX hX' d _ h.comp_left)
              (piecesTyped_tensor Cat ws h.comp_right.tensor_left (piecesTyped_tensor Cat ws
                h.comp_right.tensor_right.tensor_left (piecesTyped_ident Cat ws (listedAppend Cat (listedAppend Cat
                  (listedTake Cat hR _) hXX) (listedDrop Cat hR _)))))
      | .bendFront q d Y, h =>
          unfold Disc.insertCup
          split_ifs
          · exact start
          · exact fin
          · exact piecesTyped_comp Cat ws h.comp_left (piecesTyped_tensor Cat ws
              (Disc.piecesTyped_insertCup Xw hX hX' d _ h.comp_right.tensor_left) h.comp_right.tensor_right)

/-- **The parts of a construction (C1) with a cup pushed into it stay typed.** -/
theorem Body.piecesTyped_insertCup (Xw : Word) (hX : Cat.Listed Xw) (hX' : Cat.Listed (WordNode.dualWord Xw)) :
    ∀ (b : Body Letter (Section14Composite.Piece P)) (n : ℕ), PiecesTyped Cat ws X (b.term (plusKinds Cat ws)) →
      PiecesTyped Cat ws X ((b.insertCup (plusKinds Cat ws) n Xw).term (plusKinds Cat ws))
  | .nil, n, _ => piecesTyped_tensor Cat ws (piecesTyped_cup Cat ws hX hX') (piecesTyped_ident Cat ws (listedNil Cat))
  | .disc d r, n, h => by
      unfold Body.insertCup
      split_ifs
      · exact piecesTyped_tensor Cat ws (Disc.piecesTyped_insertCup Xw hX hX' d n h.tensor_left) h.tensor_right
      · exact piecesTyped_tensor Cat ws h.tensor_left (Body.piecesTyped_insertCup Xw hX hX' r _ h.tensor_right)
  | .leg w r, n, h => by
      have hw : Cat.Listed w := h.2 w (by simp [Body.term, Term.idents])
      unfold Body.insertCup
      split_ifs
      · exact piecesTyped_tensor Cat ws (piecesTyped_ident Cat ws (listedTake Cat hw _))
          (piecesTyped_tensor Cat ws (piecesTyped_cup Cat ws hX hX') (piecesTyped_tensor Cat ws
            (piecesTyped_ident Cat ws (listedDrop Cat hw _)) h.tensor_right))
      · exact piecesTyped_tensor Cat ws h.tensor_left (Body.piecesTyped_insertCup Xw hX hX' r _ h.tensor_right)
end

/-! ## The cup moves out of the disc -/

theorem keys_split {k : List PlusVarKey} {a b : ℕ} (h : a + b = k.length) :
    ∃ k₁ k₂ : List PlusVarKey, k = k₁ ++ k₂ ∧ k₁.length = a ∧ k₂.length = b :=
  ⟨k.take a, k.drop a, (List.take_append_drop _ _).symm, by simp; omega, by simp; omega⟩

theorem disc_out {Δ : Disc Letter (Section14Composite.Piece P)} (hv : Δ.Valid (plusKinds Cat ws))
    (ht : PiecesTyped Cat ws X (Δ.term (plusKinds Cat ws))) :
    ∀ (u v : List (Fin P.R.letters)) (e : Expr P.R.signature u v) (ps : List ℕ),
      CExpr.expandVars X (Cat.plusProgram ws) (flatten Cat ws (Δ.term (plusKinds Cat ws))) = some (⟨u, v, e⟩, ps) →
        v = (Δ.front (plusKinds Cat ws)).map X.letterOf := fun u v e ps he => by
  have h := (wordsX_flatten Cat ws _ ht u v e ps he).2
  rwa [(Disc.term_typed (plusKinds Cat ws) Δ hv).2.2] at h

theorem disc_listed {Δ : Disc Letter (Section14Composite.Piece P)} (hv : Δ.Valid (plusKinds Cat ws))
    (ht : PiecesTyped Cat ws X (Δ.term (plusKinds Cat ws))) : Cat.Listed (Δ.front (plusKinds Cat ws)) := by
  rw [← (Disc.term_typed (plusKinds Cat ws) Δ hv).2.2]
  exact tgt_listed _ (fun a ha => ⟨(ht.1 a ha).1, (ht.1 a ha).2.1⟩) ht.2

theorem body_out {b : Body Letter (Section14Composite.Piece P)} (hv : b.Valid (plusKinds Cat ws))
    (ht : PiecesTyped Cat ws X (b.term (plusKinds Cat ws))) :
    ∀ (u v : List (Fin P.R.letters)) (e : Expr P.R.signature u v) (ps : List ℕ),
      CExpr.expandVars X (Cat.plusProgram ws) (flatten Cat ws (b.term (plusKinds Cat ws))) = some (⟨u, v, e⟩, ps) →
        v = (b.front (plusKinds Cat ws)).map X.letterOf := fun u v e ps he => by
  have h := (wordsX_flatten Cat ws _ ht u v e ps he).2
  rwa [(Body.term_typed (plusKinds Cat ws) b hv).2.2] at h

theorem body_listed {b : Body Letter (Section14Composite.Piece P)} (hv : b.Valid (plusKinds Cat ws))
    (ht : PiecesTyped Cat ws X (b.term (plusKinds Cat ws))) : Cat.Listed (b.front (plusKinds Cat ws)) := by
  rw [← (Body.term_typed (plusKinds Cat ws) b hv).2.2]
  exact tgt_listed _ (fun a ha => ⟨(ht.1 a ha).1, (ht.1 a ha).2.1⟩) ht.2

theorem ident_out {w : Word} (hw : Cat.Listed w) :
    ∀ (u v : List (Fin P.R.letters)) (e : Expr P.R.signature u v) (ps : List ℕ),
      CExpr.expandVars X (Cat.plusProgram ws) (idL Cat ws w) = some (⟨u, v, e⟩, ps) → v = w.map X.letterOf :=
  fun u v e ps he => (wordsX_idL Cat ws hw u v e ps he).2

end SymPlGH.Paper.Section14Record
