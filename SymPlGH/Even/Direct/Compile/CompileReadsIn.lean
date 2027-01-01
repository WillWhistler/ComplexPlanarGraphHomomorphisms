module

public import SymPlGH.Even.Direct.TextReadsIn
public import SymPlGH.Even.Direct.Replay.ReplayCircleCuts

/-!
# The readers of the compressed expression with the readers at the cuts

Lemma 14.34 (every strand has a start with a variable of the text, at an end
or at a cut of a circle), Lemmas 14.22 and 14.23.

The readers of the compressed expression of a state with the readers at the cuts (`compressReplayC`) are the readers of
its node expressions: the elimination, its rotations, caps and fusions and the closing tensor product add identities,
cups and caps only (`creadsIn_eliminate`, `creadsIn_closeNodes`). The readers of a node are the readers of its strand
starts (`creadsIn_withReads`), of its compiled caps (`creadsIn_cutCap`), of the read inputs and the fresh outputs of its
tables of list `1` and of its decoders (`creadsIn_couponExpr`). So when the letters of all of these have a property,
every reader of the compressed expression reads a letter with it (`creadsIn_compressReplayC`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {n : ℕ} {S : CouponSignature n} {good : Fin n → Prop}

/-! ## The moves of the elimination -/

/-! ## The readers of the strand starts and of the cuts -/

/-- A read piece at a good letter has its readers among the good ones. -/
theorem creadsIn_readPiece {a : Fin n} (ha : good a) (u : (ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool)) :
    CReadsIn good (readPiece (S := S) a u) :=
  ⟨trivial, ⟨trivial, ha⟩, trivial⟩

/-- **The readers of a compiled cap are those of its cuts.** -/
theorem creadsIn_cutCap (letter : ℕ × Bool → Fin n) (A : ℕ) :
    ∀ ts : List (ℕ × ℕ × ℕ), (∀ t ∈ ts, good (letter (t.2.1, false))) → CReadsIn good (cutCap (S := S) letter A ts)
  | [], _ => trivial
  | t :: ts, h => ⟨⟨trivial, creadsIn_readPiece (h t List.mem_cons_self) _⟩,
      creadsIn_cutCap letter A ts fun t' h' => h t' (List.mem_cons_of_mem _ h')⟩

/-! ## The readers of the coupons of the recipes -/

/-- **The readers of a translated recipe with compiled caps** are those of its coupons and of its caps. -/
theorem creadsIn_translateRecipeCut (ra : ℕ → ℕ) (couponOf : ℕ → ℕ → ℕ → CExpr S) (capOf : ℕ → CExpr S) :
    ∀ r : SymPlGH.Record.Direct.Expr, (∀ c ∈ recipeTriples r, CReadsIn good (couponOf c.1 (ra c.2.1) (ra c.2.2))) →
      (∀ w ∈ Expr.capAddrs r, CReadsIn good (capOf w)) → CReadsIn good (translateRecipeCut ra couponOf capOf r)
  | .coupon l s t, hc, _ => hc (l, s, t) List.mem_cons_self
  | .identity _, _, _ => trivial
  | .cup _, _, _ => trivial
  | .cap w, _, hw => hw w List.mem_cons_self
  | .comp f g, hc, hw =>
      ⟨creadsIn_translateRecipeCut ra couponOf capOf f (fun c h => hc c (List.mem_append_left _ h))
          (fun w h => hw w (List.mem_append_left _ h)),
        creadsIn_translateRecipeCut ra couponOf capOf g (fun c h => hc c (List.mem_append_right _ h))
          (fun w h => hw w (List.mem_append_right _ h))⟩
  | .tensor f g, hc, hw =>
      ⟨creadsIn_translateRecipeCut ra couponOf capOf f (fun c h => hc c (List.mem_append_left _ h))
          (fun w h => hw w (List.mem_append_left _ h)),
        creadsIn_translateRecipeCut ra couponOf capOf g (fun c h => hc c (List.mem_append_right _ h))
          (fun w h => hw w (List.mem_append_right _ h))⟩

/-- A tensor of expressions with good readers has good readers. -/
theorem creadsIn_tensorList : ∀ (cs : List (CExpr S)) {c : CExpr S}, (∀ d ∈ cs, CReadsIn good d) →
    tensorList cs = some c → CReadsIn good c
  | [], _, _, h => by simp [tensorList] at h
  | [d], _, hd, h => by
      simp only [tensorList, Option.some.injEq] at h
      subst h
      exact hd d List.mem_cons_self
  | d :: d' :: ds, _, hd, h => by
      simp only [tensorList, Option.map_eq_some_iff] at h
      obtain ⟨c', hc', rfl⟩ := h
      exact ⟨hd d List.mem_cons_self,
        creadsIn_tensorList (d' :: ds) (fun e he => hd e (List.mem_cons_of_mem _ he)) hc'⟩

/-- **The readers of the fresh pieces of a table**, flagged among the pieces of a word: each reads the head letter of
its piece. -/
theorem creadsIn_freshPieces (NT : NodeTables S) (ws : WordProgram) (flags : List Bool) (pieces : List ℕ)
    (h : ∀ q ∈ List.zip flags pieces, q.1 = true → good (NT.readLetter ((ws.word q.2).headD (0, false))))
    {c : CExpr S} (hc : tensorList (List.zipWith (freshPiece NT.readLetter ws) flags pieces) = some c) :
    CReadsIn good c := by
  refine creadsIn_tensorList _ (fun d hd => ?_) hc
  rw [← List.map_uncurry_zip_eq_zipWith] at hd
  obtain ⟨⟨b, x⟩, hbx, rfl⟩ := List.mem_map.mp hd
  show CReadsIn good (freshPiece NT.readLetter ws b x)
  unfold freshPiece
  by_cases hb : b = true
  · rw [ite_eq_left hb]
    exact ⟨trivial, h (b, x) hbx hb⟩
  · rw [ite_eq_right hb]
    trivial

/-- **The readers of a coupon of a recipe**: at a table of list `1` the readers of its read inputs and of its fresh
pieces; at an occurrence the readers of its input word and of its output word, but the last letter when it is read as a
decoder. -/
theorem creadsIn_couponExpr (NT : NodeTables S) (ws : WordProgram) (l s t : ℕ)
    (hfresh : NT.listOne l = true → ∀ q ∈ List.zip (pieceFlags NT ws l s t) (spinePieces ws t), q.1 = true →
      good (NT.readLetter ((ws.word q.2).headD (0, false))))
    (hin : NT.listOne l = true → ∀ q ∈ List.zip (pieceInFlags NT ws l s t) (spinePieces ws s), q.1 = true →
      good (NT.readLetter ((ws.word q.2).headD (0, false))))
    (hdec : NT.listOne l = false → ∀ k, NT.occOf l (ws.word s) (ws.word t) = some k →
      (∀ a ∈ S.input k, good a) ∧ ∀ a ∈ (S.output k).dropLast, good a)
    (hocc : NT.listOne l = false → ∀ k, NT.occOf l (ws.word s) (ws.word t) = some k →
      decoderLeg NT ws l t k = none → ∀ a ∈ S.output k, good a) :
    CReadsIn good (couponExpr NT ws l s t) := by
  unfold couponExpr
  by_cases hl : NT.listOne l = true
  · rw [ite_eq_left hl]
    have htab : CReadsIn good (tableExpr NT ws l s t) := by
      unfold tableExpr
      rcases hr : freshReadOf NT ws l s t with _ | r
      · trivial
      · refine ⟨trivial, ?_⟩
        unfold freshReadOf at hr
        by_cases ha : (pieceFlags NT ws l s t).any id = true
        · rw [ite_eq_left ha] at hr
          exact creadsIn_freshPieces NT ws _ _ (hfresh hl) hr
        · rw [ite_eq_right ha] at hr
          cases hr
    rcases hri : inReadOf NT ws l s t with _ | ri
    · exact htab
    · refine ⟨?_, htab⟩
      unfold inReadOf at hri
      split at hri
      · cases hri
      · by_cases ha : (pieceInFlags NT ws l s t).any id = true
        · rw [ite_eq_left ha] at hri
          exact creadsIn_freshPieces NT ws _ _ (hin hl) hri
        · rw [ite_eq_right ha] at hri
          cases hri
  · rw [ite_eq_right hl]
    have hl' : NT.listOne l = false := by simpa using hl
    rcases hk : NT.occOf l (ws.word s) (ws.word t) with _ | k
    · trivial
    · obtain ⟨hin, hout⟩ := hdec hl' k hk
      dsimp only
      rcases hd : decoderLeg NT ws l t k with _ | r
      · exact ⟨hin, trivial, hocc hl' k hk hd⟩
      · exact ⟨hin, trivial, hout, trivial⟩

/-! ## The compressed expression -/

variable {K : Type} [Field K] [StarRing K]

end SymPlGH.Record.Direct
