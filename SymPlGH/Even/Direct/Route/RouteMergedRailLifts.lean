module

public import SymPlGH.Even.Direct.TD.TDPiecesRun

/-!
# The values of the rail keys with their rails put back follow the lifts of their letters

Lemmas 14.36 and 14.37 (the rails are put back into the values of the keys), at the typed datum
of Section 13.

At a key one of whose pieces carries a rail, the value with the rails put back is the concatenation of the terms of
its pieces, so its letters are the letters of the pieces (`decoSelLetters_mergeKey_rail`, from
`decoSelLetters_catTerms_pieceTerm`). A term along one path whose
decorated letters are at most one has references of at most one letter (`refsOneLetter_of_pathTerm`); so a stretch of
at most one letter is read by references of at most one letter (`refsOneLetter_refSliceM`), and so is the value of a
rail key whose stretches have at most one letter (`refsOneLetter_mergeKey_rail`).

At a word node whose turn coordinates read one run, the value of a rail key whose pieces read the read word follows
the lifts of the turn coordinates (`selLiftsFollow_mergeKey_of_run`); at a word node whose stretches have at most one
letter it follows any lifts as long as its letters (`selLiftsFollow_mergeKey_of_short`). At the route the read cups,
the caps and the identities read one run and the stretches of the rail keys of the tables have at most one letter, so
the merged value of every rail key follows the lifts of the turn coordinates of its word node
(`mergedLiftsFollow_route`), and of the turn coordinates of the expression (`mergedLiftsFollow_slotLifts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The blocks of the stretches and the letters of the values of the rail keys -/

section Blocks

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} {G : Type} [Group G] (P : DecoProgram) (dv : ℕ → G)

omit [Group G] in
/-- The runs of a list of flags have, together, as many letters as the list. -/
theorem sum_flagRuns : ∀ l : List Bool, ((flagRuns l).map Prod.snd).sum = l.length
  | [] => rfl
  | f :: l => by
      have ih := sum_flagRuns l
      rw [flagRuns]
      split
      · rename_i g n rest h
        rw [h] at ih
        simp only [List.map_cons, List.sum_cons] at ih
        split_ifs
        · simp only [List.map_cons, List.sum_cons, List.length_cons]
          omega
        · simp only [List.map_cons, List.sum_cons, List.length_cons]
          omega
      · rename_i h
        rw [h] at ih
        simp only [List.map_nil, List.sum_nil] at ih
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons]
        omega

omit [Group G] in
/-- The runs placed from a place read, block after block, the stretch of their total length from that place. -/
theorem flatMap_placeRuns {α : Type} (W : List α) : ∀ (x k : ℕ) (rs : List (Bool × ℕ)),
    (placeRuns x k rs).flatMap (fun q => (W.drop q.2.1).take q.2.2.1) = (W.drop x).take (rs.map Prod.snd).sum
  | _, _, [] => by simp [placeRuns]
  | x, k, (f, n) :: rest => by
      simp only [placeRuns, List.flatMap_cons, List.map_cons, List.sum_cons]
      rw [flatMap_placeRuns W (x + n) _ rest, List.take_add, List.drop_drop]

omit [Group G] in
/-- Every block placed from runs is one of the runs. -/
theorem mem_placeRuns : ∀ (x k : ℕ) (rs : List (Bool × ℕ)) (q : Bool × ℕ × ℕ × ℕ), q ∈ placeRuns x k rs →
    (q.1, q.2.2.1) ∈ rs
  | _, _, [], _, h => by simp [placeRuns] at h
  | x, k, (f, n) :: rest, q, h => by
      simp only [placeRuns, List.mem_cons] at h
      rcases h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_placeRuns _ _ rest q h)

omit [Group G] in
/-- A member of a list of flagged lengths has length at most the total. -/
theorem le_sum_of_mem_snd : ∀ (rs : List (Bool × ℕ)) (f : Bool) (n : ℕ), (f, n) ∈ rs → n ≤ (rs.map Prod.snd).sum
  | [], _, _, h => absurd h List.not_mem_nil
  | (g, m) :: rest, f, n, h => by
      simp only [List.mem_cons, Prod.mk.injEq] at h
      simp only [List.map_cons, List.sum_cons]
      rcases h with ⟨-, rfl⟩ | h
      · omega
      · have := le_sum_of_mem_snd rest f n h
        omega

omit [Group G] in
/-- **The blocks of a stretch read the stretch**, block after block, in every list as long as the word. -/
theorem flatMap_railBlocks {α : Type} (rail : Letter → Bool) (W : DecoWord) (V : List α) (hV : V.length = W.length)
    (s e : ℕ) :
    (railBlocks rail W s e).flatMap (fun q => (V.drop q.2.1).take q.2.2.1) = (V.drop s).take (e - s) := by
  rw [railBlocks, flatMap_placeRuns, sum_flagRuns, List.length_map, List.length_take, List.length_drop, ← hV]
  by_cases h : e - s ≤ V.length - s
  · rw [Nat.min_eq_left h]
  · rw [Nat.min_eq_right (by omega), List.take_of_length_le (by rw [List.length_drop]),
      List.take_of_length_le (by rw [List.length_drop]; omega)]

omit [Group G] in
/-- **A block of a stretch is at most as long as the stretch.** -/
theorem length_le_of_mem_railBlocks (rail : Letter → Bool) (W : DecoWord) (s e : ℕ) (q : Bool × ℕ × ℕ × ℕ)
    (hq : q ∈ railBlocks rail W s e) : q.2.2.1 ≤ ((W.drop s).take (e - s)).length := by
  have h := le_sum_of_mem_snd _ _ _ (mem_placeRuns _ _ _ q hq)
  rwa [sum_flagRuns, List.length_map] at h

/-- The letters of the stretch of a node along one path are the letters of the node between its places. -/
theorem decoSelLetters_refSliceM_of (lo : Letter → Fin R₀.letters) (i : ℕ) (x : G) (b : Bool) (s e : ℕ) :
    decoSelLetters lo P (refSliceM (R := R₀) P dv i x b s e) =
      ((((decoWordAt P i b).map Prod.fst).map lo).drop s).take (e - s) := by
  rw [decoSelLetters_eq_expandM P lo _ (pathTerm_refSliceM P dv i x b s e), ← map_letter_letterValue dv lo,
    expandM_refSliceM]
  simp only [List.map_take, List.map_drop, List.map_map]
  rfl

/-- **The blocks off the rails of the stretches of a rail key read the letters of the stretches**: at every block off
the rails of a stretch whose part is a reference, the node of the reference between the places of the block among the
letters off the rails has the letters of the stretch between the places of the block. -/
def BlocksAligned (lo : Letter → Fin R₀.letters) (rail : Letter → Bool) (τ : DecoSel R₀ ℕ)
    (pieces : List (KeyPiece R₀)) : Prop :=
  ∀ w b s e p, (.inr (w, b, s, e, p) : KeyPiece R₀) ∈ pieces → ∀ x n k,
    (false, x, n, k) ∈ railBlocks rail (decoWordAt P w b) s e → ∀ j m b', p.bind (leafRef τ) = some (j, m, b') →
      ((((decoWordAt P j b').map Prod.fst).map lo).drop k).take n =
        ((((decoWordAt P w b).map Prod.fst).map lo).drop x).take n

/-- The letters of the concatenation of the terms of pieces whose blocks off the rails read their stretches are the
letters of the pieces. -/
theorem decoSelLetters_catTerms_pieceTerm (lo : Letter → Fin R₀.letters) (rail : Letter → Bool) (τ : DecoSel R₀ ℕ) :
    ∀ pieces : List (KeyPiece R₀), BlocksAligned P lo rail τ pieces →
      decoSelLetters lo P (catTerms (pieces.map (pieceTerm P dv rail τ))) = pieces.flatMap (pieceLetters lo P)
  | [], _ => rfl
  | .inl _ :: rest, h => by
      simp only [List.map_cons, catTerms, decoSelLetters, pieceTerm, List.flatMap_cons, pieceLetters,
        decoSelLetters_catTerms_pieceTerm lo rail τ rest fun w b s e p hm => h w b s e p (List.mem_cons_of_mem _ hm)]
  | .inr (w, b, s, e, p) :: rest, h => by
      have hrest := decoSelLetters_catTerms_pieceTerm lo rail τ rest fun w b s e p hm =>
        h w b s e p (List.mem_cons_of_mem _ hm)
      have hblk : ∀ blks : List (Bool × ℕ × ℕ × ℕ), (∀ q ∈ blks, q ∈ railBlocks rail (decoWordAt P w b) s e) →
          decoSelLetters lo P (catTerms (blks.map (blockTerm P dv τ w b p))) =
            blks.flatMap fun q => ((((decoWordAt P w b).map Prod.fst).map lo).drop q.2.1).take q.2.2.1 := by
        intro blks
        induction blks with
        | nil => intro _; rfl
        | cons q qs ih =>
            intro hq
            simp only [List.map_cons, catTerms, decoSelLetters, List.flatMap_cons,
              ih fun q' hq' => hq q' (List.mem_cons_of_mem _ hq')]
            congr 1
            obtain ⟨f, x, n, k⟩ := q
            cases f with
            | true =>
                simp only [blockTerm]
                rw [decoSelLetters_refSliceM_of, Nat.add_sub_cancel_left]
            | false =>
                simp only [blockTerm]
                cases hp : p.bind (leafRef τ) with
                | none =>
                    simp only
                    rw [decoSelLetters_refSliceM_of, Nat.add_sub_cancel_left]
                | some r =>
                    obtain ⟨j, m, b'⟩ := r
                    simp only
                    rw [decoSelLetters_refSliceM_of, Nat.add_sub_cancel_left]
                    exact h w b s e p List.mem_cons_self x n k (hq _ List.mem_cons_self) j m b' hp
      simp only [List.map_cons, catTerms, decoSelLetters, pieceTerm, List.flatMap_cons, pieceLetters, hrest,
        hblk _ fun q hq => hq]
      rw [flatMap_railBlocks rail (decoWordAt P w b) _ (by simp) s e]

/-- **The letters of the value of a rail key with its rails put back are the letters of its pieces** (Lemma 14.37), when
its blocks off the rails read the letters of its stretches. -/
theorem decoSelLetters_mergeKey_rail (lo : Letter → Fin R₀.letters) (rail : Letter → Bool) (τ : DecoSel R₀ ℕ)
    (pieces : List (KeyPiece R₀)) (h : pieces.any (pieceHasRail P rail) = true)
    (hblk : BlocksAligned P lo rail τ pieces) :
    decoSelLetters lo P (mergeKey P dv rail τ pieces) = piecesLetters lo P pieces := by
  simp only [mergeKey, h, ↓reduceIte]
  exact decoSelLetters_catTerms_pieceTerm P dv lo rail τ pieces hblk

/-- **The letters a block reads with their values**: a block on the rails, or of a part that is no reference, the
letters of the node of the piece at its places under the unit; a block off the rails the letters of the node of the
reference of its part at its places among the letters off the rails, under the member of the part. -/
def blockReads (τ : DecoSel R₀ ℕ) (w : ℕ) (b : Bool) (p : Option ℕ) :
    Bool × ℕ × ℕ × ℕ → List ((Letter × (ℕ × ℕ)) × G)
  | (true, x, n, _) => ((((decoWordAt P w b).map fun u => (u, (1 : G))).map (letterValue dv)).drop x).take n
  | (false, x, n, k) =>
      match p.bind (leafRef τ) with
      | some (j, m, b') => ((((decoWordAt P j b').map fun u => (u, dv m)).map (letterValue dv)).drop k).take n
      | none => ((((decoWordAt P w b).map fun u => (u, (1 : G))).map (letterValue dv)).drop x).take n

/-- **The letters a piece reads with their values**: none at an explicit word; at a stretch, those of its blocks. -/
def pieceReads (rail : Letter → Bool) (τ : DecoSel R₀ ℕ) : KeyPiece R₀ → List ((Letter × (ℕ × ℕ)) × G)
  | .inl _ => []
  | .inr (w, b, s, e, p) => (railBlocks rail (decoWordAt P w b) s e).flatMap (blockReads P dv τ w b p)

/-- **The terms of the pieces read the letters of the pieces**, piece by piece. -/
theorem expandM_catTerms_pieceTerm (rail : Letter → Bool) (τ : DecoSel R₀ ℕ) : ∀ pieces : List (KeyPiece R₀),
    (expandM P (catTerms (pieces.map (pieceTerm P dv rail τ)))).map (letterValue dv) =
      pieces.flatMap (pieceReads P dv rail τ)
  | [] => rfl
  | .inl _ :: rest => by
      simp only [List.map_cons, catTerms, expandM, pieceTerm, List.nil_append, List.flatMap_cons, pieceReads,
        expandM_catTerms_pieceTerm rail τ rest]
  | .inr (w, b, s, e, p) :: rest => by
      have hblk : ∀ blks : List (Bool × ℕ × ℕ × ℕ),
          (expandM P (catTerms (blks.map (blockTerm P dv τ w b p)))).map (letterValue dv) =
            blks.flatMap (blockReads P dv τ w b p) := by
        intro blks
        induction blks with
        | nil => rfl
        | cons q qs ih =>
            simp only [List.map_cons, catTerms, expandM, List.map_append, List.flatMap_cons, ih]
            congr 1
            obtain ⟨f, x, n, k⟩ := q
            cases f with
            | true =>
                simp only [blockTerm, blockReads]
                rw [expandM_refSliceM, Nat.add_sub_cancel_left]
            | false =>
                simp only [blockTerm, blockReads]
                cases p.bind (leafRef τ) with
                | none =>
                    simp only
                    rw [expandM_refSliceM, Nat.add_sub_cancel_left]
                | some r =>
                    obtain ⟨j, m, b'⟩ := r
                    simp only
                    rw [expandM_refSliceM, Nat.add_sub_cancel_left]
      simp only [List.map_cons, catTerms, expandM, pieceTerm, List.map_append, List.flatMap_cons, pieceReads,
        hblk, expandM_catTerms_pieceTerm rail τ rest]

/-- **The value of a key with a rail reads the letters of its pieces** (Lemmas 14.36 and 14.37): its letters with
their values are, piece by piece and block by block, the letters of the node of every block between its places, the
blocks on the rails under the unit, the blocks off the rails from the node of the reference of their part under its
member, its explicit words reading no letter of the program. -/
theorem expandM_mergeKey_rail (rail : Letter → Bool) (τ : DecoSel R₀ ℕ) (pieces : List (KeyPiece R₀))
    (h : pieces.any (pieceHasRail P rail) = true) :
    (expandM P (mergeKey P dv rail τ pieces)).map (letterValue dv) = pieces.flatMap (pieceReads P dv rail τ) := by
  simp only [mergeKey, h, ↓reduceIte]
  exact expandM_catTerms_pieceTerm P dv rail τ pieces

omit [Group G] in
/-- **The references of a term along one path with at most one decorated letter have at most one letter.** -/
theorem refsOneLetter_of_pathTerm {M : Type} : ∀ σ : DecoSel R₀ M, PathTerm σ → (expandM P σ).length ≤ 1 →
    RefsOneLetter P σ
  | .lit _, _, _ => trivial
  | .ref j x b, _, h => by
      simp only [expandM, List.length_map] at h
      exact h
  | .cat x y, h, hl => by
      simp only [expandM, List.length_append] at hl
      exact ⟨refsOneLetter_of_pathTerm x h.1 (by omega), refsOneLetter_of_pathTerm y h.2 (by omega)⟩
  | .dupRef _ _ _ _, h, _ => h.elim

/-- **A stretch of at most one letter is read by references of at most one letter.** -/
theorem refsOneLetter_refSliceM (i : ℕ) (x : G) (b : Bool) (s e : ℕ) (h : e - s ≤ 1) :
    RefsOneLetter P (refSliceM (R := R₀) P dv i x b s e) := by
  refine refsOneLetter_of_pathTerm P _ (pathTerm_refSliceM P dv i x b s e) ?_
  have hl := congrArg List.length (expandM_refSliceM (R := R₀) P dv i x b s e)
  rw [List.length_map, List.length_take] at hl
  omega

omit [Group G] in
/-- The references of a concatenation of terms with references of at most one letter have at most one letter. -/
theorem refsOneLetter_catTerms {M : Type} : ∀ ts : List (DecoSel R₀ M), (∀ t ∈ ts, RefsOneLetter P t) →
    RefsOneLetter P (catTerms ts)
  | [], _ => trivial
  | t :: ts, h => ⟨h t List.mem_cons_self, refsOneLetter_catTerms ts fun u hu => h u (List.mem_cons_of_mem _ hu)⟩

/-- **The value of a rail key whose stretches have at most one letter has references of at most one letter**: every
block of such a stretch has at most one letter. -/
theorem refsOneLetter_mergeKey_rail (lo : Letter → Fin R₀.letters) (rail : Letter → Bool) (τ : DecoSel R₀ ℕ)
    (pieces : List (KeyPiece R₀)) (h : pieces.any (pieceHasRail P rail) = true)
    (hshort : ∀ w b s e p, (.inr (w, b, s, e, p) : KeyPiece R₀) ∈ pieces →
      (pieceLetters lo P (.inr (w, b, s, e, p))).length ≤ 1) :
    RefsOneLetter P (mergeKey P dv rail τ pieces) := by
  simp only [mergeKey, h, ↓reduceIte]
  refine refsOneLetter_catTerms P _ fun t ht => ?_
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ht
  rcases q with s | ⟨w, b, s, e, p⟩
  · trivial
  · refine refsOneLetter_catTerms P _ fun u hu => ?_
    obtain ⟨⟨f, x, n, k⟩, hb, rfl⟩ := List.mem_map.mp hu
    have hn := length_le_of_mem_railBlocks rail (decoWordAt P w b) s e _ hb
    have hs := hshort w b s e p hq
    simp only [pieceLetters, List.length_take, List.length_drop, List.length_map] at hs
    simp only [List.length_take, List.length_drop] at hn
    have hn1 : n ≤ 1 := by omega
    cases f with
    | true =>
        simp only [blockTerm]
        exact refsOneLetter_refSliceM P dv w 1 b x (x + n) (by omega)
    | false =>
        simp only [blockTerm]
        cases p.bind (leafRef τ) with
        | none =>
            simp only
            exact refsOneLetter_refSliceM P dv w 1 b x (x + n) (by omega)
        | some r =>
            obtain ⟨j, m, b'⟩ := r
            simp only
            exact refsOneLetter_refSliceM P dv j (dv m) b' k (k + n) (by omega)

end Blocks

/-! ## The lifts at the word nodes -/

section Nodes

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {wp : CExpr R₀.signature → List ℕ} (P : DecoProgram) (rail : Letter → Bool) (σ : DecoSel R₀ ℕ)
  (pieces : List (KeyPiece R₀))

/-- **At a word node reading one run, the value of a rail key whose pieces read the read word follows the lifts of
the turn coordinates** (Lemma 13.25). -/
theorem selLiftsFollow_mergeKey_of_run {ρ : H} {J : CExpr R₀.signature} {E : Σ u v, OExpr R₀.signature u v}
    {ps : List ℕ} (hE : CExpr.expandVars X ws J = some (E, ps)) (hwp : wp J = readSlots E.2.2)
    (hrail : pieces.any (pieceHasRail P rail) = true) (hblk : BlocksAligned P X.letterOf rail σ pieces)
    (hlet : piecesLetters X.letterOf P pieces = Expr.readLetters E.2.2) (hrun : ReadsInRun T E.2.2) :
    SelLiftsFollow T X.letterOf P (mergeKey P pv rail σ pieces) (nodeSlotLifts T X ws wp ρ J) := by
  obtain ⟨l, hl⟩ := hrun ρ
  rw [nodeSlotLifts_eq_readLifts hE hwp, hl]
  refine selLiftsFollow_of_run T X.letterOf P _ _ l ?_
  rw [decoSelLetters_mergeKey_rail P pv X.letterOf rail σ pieces hrail hblk, hlet,
    List.take_of_length_le (by rw [length_runLifts, List.length_map])]

/-- **At a word node, the value of a rail key whose stretches have at most one letter follows the lifts of the turn
coordinates** when its letters are at most as many (Lemma 13.25). -/
theorem selLiftsFollow_mergeKey_of_short {ρ : H} {J : CExpr R₀.signature} {E : Σ u v, OExpr R₀.signature u v}
    {ps : List ℕ} (hE : CExpr.expandVars X ws J = some (E, ps)) (hwp : wp J = readSlots E.2.2)
    (hrail : pieces.any (pieceHasRail P rail) = true) (hblk : BlocksAligned P X.letterOf rail σ pieces)
    (hlet : (piecesLetters X.letterOf P pieces).length ≤ (readSlots E.2.2).length)
    (hshort : ∀ w b s e p, (.inr (w, b, s, e, p) : KeyPiece R₀) ∈ pieces →
      (pieceLetters X.letterOf P (.inr (w, b, s, e, p))).length ≤ 1) :
    SelLiftsFollow T X.letterOf P (mergeKey P pv rail σ pieces) (nodeSlotLifts T X ws wp ρ J) := by
  refine selLiftsFollow_of_oneLetter T X.letterOf P _ _
    (refsOneLetter_mergeKey_rail P pv X.letterOf rail σ pieces hrail hshort) ?_
  rw [decoSelLetters_mergeKey_rail P pv X.letterOf rail σ pieces hrail hblk, nodeSlotLifts_eq_readLifts hE hwp,
    T.length_readLifts]
  exact hlet

end Nodes

/-! ## The rail keys of the route -/

section Route

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  (P : DecoProgram) (rail : Letter → Bool) (turns : List (ℕ × DecoSel R₀ ℕ)) (origins : ℕ → List (KeyPiece R₀))
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (letterCap : ∀ a : Letter, OExpr R₀.signature [X.letterOf (dualLetter a), X.letterOf a] [])
  (railC : Letter → Bool)

/-- **The pieces of a rail key read the read word of its word node.** -/
def MergedPiecesFit (J : CExpr R₀.signature) (off : ℕ) : Prop :=
  (origins off).any (pieceHasRail P rail) = true → ∀ (E : Σ u v, OExpr R₀.signature u v) (ps : List ℕ),
    CExpr.expandVars X ws J = some (E, ps) → piecesLetters X.letterOf P (origins off) = Expr.readLetters E.2.2

/-- **The stretches of a rail key of a table have at most one letter.** -/
def MergedTableShort (J : CExpr R₀.signature) (off : ℕ) : Prop :=
  (origins off).any (pieceHasRail P rail) = true → ∀ l s t, J = .table l s t →
    ∀ w b s' e p, (.inr (w, b, s', e, p) : KeyPiece R₀) ∈ origins off →
      (pieceLetters X.letterOf P (.inr (w, b, s', e, p))).length ≤ 1

/-- **The blocks off the rails of a rail key read the letters of its stretches** (`BlocksAligned` at the key). -/
def MergedBlocks (off : ℕ) : Prop :=
  (origins off).any (pieceHasRail P rail) = true →
    BlocksAligned P X.letterOf rail ((turns.lookup off).getD (.lit [])) (origins off)

/-- **The merged value of a rail key follows the lifts of the turn coordinates of its word node.** -/
def MergedFollow (ρ : H) (J : CExpr R₀.signature) (off : ℕ) : Prop :=
  (origins off).any (pieceHasRail P rail) = true →
    SelLiftsFollow T X.letterOf P (mergedOracle P pv rail turns origins off)
      (nodeSlotLifts T X ws (turnCoords X letterCup ws) ρ J)

/-- **The merged value of a rail key of a word node of the route follows the lifts of its turn coordinates** (Section
13 and Lemma 14.37): at a read cup, a cap or an identity the turn coordinates read one run, read by the pieces; at a
table the stretches have at most one letter. -/
theorem mergedFollow_node (hcupX : ∀ w, X.cup w = some (readCup X.letterOf letterCup w))
    (hcapX : ∀ w, X.cap w = some (wordCapAt X.letterOf letterCap railC w))
    (hcup_r : ∀ a, readSlots (letterCup a) = []) (hcapR : ∀ a, readSlots (letterCap a) = []) (ρ : H)
    (J : CExpr R₀.signature) (off : ℕ) (hexp : ∃ E ps, CExpr.expandVars X ws J = some (E, ps))
    (hfit : MergedPiecesFit (X := X) (ws := ws) P rail origins J off)
    (hshort : MergedTableShort (X := X) P rail origins J off) (hblk : MergedBlocks (X := X) P rail turns origins off)
    (hword : ∀ f g, J ≠ .comp f g) (hword' : ∀ f g, J ≠ .tensor f g) (hocc : ∀ k, J ≠ .occ k)
    (hread : ∀ a, J ≠ .read a) (hsel : ∀ ls, J ≠ .select ls) :
    MergedFollow (T := T) (ws := ws) hτ pv P rail turns origins letterCup ρ J off := by
  intro hrail
  obtain ⟨E, ps, hE⟩ := hexp
  have hlet := hfit hrail E ps hE
  unfold mergedOracle
  cases J with
  | table l s t =>
      have hE' := hE
      simp only [CExpr.expandVars, Option.map_eq_some_iff] at hE'
      obtain ⟨e, he, hEe⟩ := hE'
      cases hEe
      have hwp : turnCoords X letterCup ws (.table l s t) = readSlots e := by simp only [turnCoords, he]
      refine selLiftsFollow_mergeKey_of_short hτ pv P rail _ _ hE hwp hrail (hblk hrail) ?_ (hshort hrail l s t rfl)
      rw [hlet, length_readLetters]
  | identity q =>
      have hE' := hE
      simp only [CExpr.expandVars, Option.some.injEq] at hE'
      cases hE'
      exact selLiftsFollow_mergeKey_of_run hτ pv P rail _ _ hE rfl hrail (hblk hrail) hlet
        (readsInRun_of_readSlots T rfl)
  | cup q =>
      have hE' := hE
      simp only [CExpr.expandVars, hcupX, Option.map_some, Option.some.injEq] at hE'
      cases hE'
      refine selLiftsFollow_mergeKey_of_run hτ pv P rail _ _ hE ?_ hrail (hblk hrail) hlet
        (readsInRun_readCup T X.letterOf letterCup hcup_r _)
      change _ = (readSlots (wordCup X.letterOf letterCup (portWordAt ws q))).map (· + 1) ++ _
      rw [readSlots_wordCup_of hcup_r, readSlots_readsOn]
      rfl
  | cap q =>
      have hE' := hE
      simp only [CExpr.expandVars, hcapX, Option.map_some, Option.some.injEq] at hE'
      cases hE'
      exact selLiftsFollow_mergeKey_of_run hτ pv P rail _ _ hE (turnCoords_cap_of (hcapX _)) hrail (hblk hrail) hlet
        (readsInRun_wordCapAt T X.letterOf letterCap hcapR railC _)
  | comp f g => exact absurd rfl (hword f g)
  | tensor f g => exact absurd rfl (hword' f g)
  | occ k => exact absurd rfl (hocc k)
  | read a => exact absurd rfl (hread a)
  | select ls => exact absurd rfl (hsel ls)

/-- The merged values of the rail keys of the word nodes of an expression whose word nodes have expansions follow the
lifts of their turn coordinates, from the pieces reading the read words and the short stretches of the tables. -/
theorem mergedLiftsFollow_of_fits (hcupX : ∀ w, X.cup w = some (readCup X.letterOf letterCup w))
    (hcapX : ∀ w, X.cap w = some (wordCapAt X.letterOf letterCap railC w))
    (hcup_r : ∀ a, readSlots (letterCup a) = []) (hcapR : ∀ a, readSlots (letterCap a) = [])
    (hblk : ∀ o, MergedBlocks (X := X) P rail turns origins o) :
    ∀ (c : CExpr R₀.signature) (ρ : H) (off : ℕ),
      WordNodesFit T X ws (fun _ J _ => ∃ E ps, CExpr.expandVars X ws J = some (E, ps)) ρ c off →
      WordNodesFit T X ws (fun _ J o => MergedPiecesFit (X := X) (ws := ws) P rail origins J o) ρ c off →
      WordNodesFit T X ws (fun _ J o => MergedTableShort (X := X) P rail origins J o) ρ c off →
      WordNodesFit T X ws (MergedFollow (T := T) (ws := ws) hτ pv P rail turns origins letterCup) ρ c off
  | .comp f g, ρ, off, hexp, hfit, hshort =>
      ⟨mergedLiftsFollow_of_fits hcupX hcapX hcup_r hcapR hblk f ρ off hexp.1 hfit.1 hshort.1,
        mergedLiftsFollow_of_fits hcupX hcapX hcup_r hcapR hblk g ρ _ hexp.2 hfit.2 hshort.2⟩
  | .tensor f g, ρ, off, hexp, hfit, hshort =>
      ⟨mergedLiftsFollow_of_fits hcupX hcapX hcup_r hcapR hblk f _ off hexp.1 hfit.1 hshort.1,
        mergedLiftsFollow_of_fits hcupX hcapX hcup_r hcapR hblk g ρ _ hexp.2 hfit.2 hshort.2⟩
  | .table _ _ _, ρ, off, hexp, hfit, hshort =>
      mergedFollow_node hτ pv P rail turns origins letterCup letterCap railC hcupX hcapX hcup_r hcapR ρ _ off hexp
        hfit hshort (hblk off) (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ h => by cases h)
        (fun _ h => by cases h) (fun _ h => by cases h)
  | .identity _, ρ, off, hexp, hfit, hshort =>
      mergedFollow_node hτ pv P rail turns origins letterCup letterCap railC hcupX hcapX hcup_r hcapR ρ _ off hexp
        hfit hshort (hblk off) (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ h => by cases h)
        (fun _ h => by cases h) (fun _ h => by cases h)
  | .cup _, ρ, off, hexp, hfit, hshort =>
      mergedFollow_node hτ pv P rail turns origins letterCup letterCap railC hcupX hcapX hcup_r hcapR ρ _ off hexp
        hfit hshort (hblk off) (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ h => by cases h)
        (fun _ h => by cases h) (fun _ h => by cases h)
  | .cap _, ρ, off, hexp, hfit, hshort =>
      mergedFollow_node hτ pv P rail turns origins letterCup letterCap railC hcupX hcapX hcup_r hcapR ρ _ off hexp
        hfit hshort (hblk off) (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ h => by cases h)
        (fun _ h => by cases h) (fun _ h => by cases h)
  | .occ _, _, _, _, _, _ => trivial
  | .read _, _, _, _, _, _ => trivial
  | .select _, _, _, _, _, _ => trivial

/-- **The merged values of the rail keys of the word nodes of the route follow the lifts of their turn coordinates**,
from the pieces reading the read words and the short stretches of the tables, at an expression with an expansion. -/
theorem mergedLiftsFollow_route (hcupX : ∀ w, X.cup w = some (readCup X.letterOf letterCup w))
    (hcapX : ∀ w, X.cap w = some (wordCapAt X.letterOf letterCap railC w))
    (hcup_r : ∀ a, readSlots (letterCup a) = []) (hcapR : ∀ a, readSlots (letterCap a) = [])
    (c : CExpr R₀.signature) (ρ : H) (off : ℕ) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars X ws c = some (E, ps))
    (hfit : WordNodesFit T X ws (fun _ J o => MergedPiecesFit (X := X) (ws := ws) P rail origins J o) ρ c off)
    (hshort : WordNodesFit T X ws (fun _ J o => MergedTableShort (X := X) P rail origins J o) ρ c off)
    (hblk : ∀ o, MergedBlocks (X := X) P rail turns origins o) :
    WordNodesFit T X ws (MergedFollow (T := T) (ws := ws) hτ pv P rail turns origins letterCup) ρ c off :=
  mergedLiftsFollow_of_fits hτ pv P rail turns origins letterCup letterCap railC hcupX hcapX hcup_r hcapR hblk c ρ off
    (wordNodesFit_expands T X ws c ρ off hE) hfit hshort

/-- **The merged value of every rail key of the route follows the lifts of its turn coordinates in the expression**
(Lemma 13.25), word node by word node in the order of the word nodes. -/
theorem mergedLiftsFollow_slotLifts (c : CExpr R₀.signature)
    (h : WordNodesFit T X ws (MergedFollow (T := T) (ws := ws) hτ pv P rail turns origins letterCup) 1 c 0) :
    ∀ off < nWord c, (origins off).any (pieceHasRail P rail) = true →
      SelLiftsFollow T X.letterOf P (mergedOracle P pv rail turns origins off)
        ((slotLiftsC T X ws (turnCoords X letterCup ws) (EvenProg.outPC T X ws) 1 c).getD off []) := by
  intro off hoff
  have := slotLifts_of_wordNodesFit (wp := turnCoords X letterCup ws)
    (fun o ls => (origins o).any (pieceHasRail P rail) = true →
      SelLiftsFollow T X.letterOf P (mergedOracle P pv rail turns origins o) ls) c 1 0 h off hoff
  simpa only [Nat.zero_add] using this

end Route

end SymPlGH.Record.Direct
