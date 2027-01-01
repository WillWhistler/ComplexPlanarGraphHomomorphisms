module

public import SymPlGH.Even.Direct.Cut.CutKeySegs
public import SymPlGH.Even.Direct.Cut.CutKeySegsC2
public import SymPlGH.Even.Direct.TD.TDOracleMerge

/-!
# The pieces of the letters read at a key

Lemmas 14.22 and 14.23. The compact value of a key reads the letters of the value off the rails, one
part for each segment. A
reader that puts the rails back reads the letters of the value as pieces (`KeyPiece`, the pieces of the merged oracle,
with their letters `pieceLetters`): the literal letters of a table, or a stretch of the word of a node of the decorated
program read forward or as its dual, rails included, each stretch with the number of the part of the compact value it
carries, or with no part at a rail letter read alone (`passPieces`, `originPieces`, `inputPieces`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Algorithm.Bands
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (WInfo winfo windowsOf)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

namespace CutGraph

section Pieces

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- A piece before the numbering of the parts: whether a stretch carries a part. -/
abbrev RawPiece (R : RecordDatum L) := SelWord R ⊕ (ℕ × Bool × ℕ × ℕ × Bool)

/-- **The parts numbered in order** from `i`: a stretch carrying a part gets the next number. -/
def numberPieces : ℕ → List (RawPiece R) → List (KeyPiece R)
  | _, [] => []
  | i, .inl s :: ps => .inl s :: numberPieces i ps
  | i, .inr (w, b, s, e, true) :: ps => .inr (w, b, s, e, some i) :: numberPieces (i + 1) ps
  | i, .inr (w, b, s, e, false) :: ps => .inr (w, b, s, e, none) :: numberPieces i ps

end Pieces

section Owner

variable {L : ExactFieldPresentation} {R : RecordDatum L} (X : CompressedExpansion R.signature)
  (NT : NodeTables R.signature) (Dd : ReplayDeco) (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ)
  (coreOf : ℕ → Option CoreKind) (rail : Letter → Bool) (p : MacroState)

/-- **The piece of one letter of a word** of an owner: forward at its place, or dualized at the mirrored place of the
dual reading; carrying a part off the rails. -/
def letterPiece (t j : ℕ) (d : Bool) : RawPiece R :=
  if d then .inr (Dd.raOf p t, false, (Dd.segsAt p (Dd.raOf p t)).length - 1 - j,
      (Dd.segsAt p (Dd.raOf p t)).length - j, !rail (Expr.letterOf p.1.1 (t, j)))
  else .inr (Dd.raOf p t, true, j, j + 1, !rail (Expr.letterOf p.1.1 (t, j)))

/-- **The pieces read at the word nodes of an owner recipe** (as `passReadSegs`, key by key): a transport its first
target letter; a strip the first `k` letters of its target, then the last `k` of its dual reading; a leaf every target
letter at its four slots; another table of list `1` its literal letters; a read cup its word, then its dual reading; a
read cap off the rails its dual reading, then its word. -/
def passPieces : SymPlGH.Record.Direct.Expr → ℕ → List (ℕ × List (RawPiece R))
  | .coupon l s t, offW =>
      if NT.listOne l then
        if l = transportLabel then
          [(offW + inWords NT (Dd.words p) l (Dd.raOf p s) (Dd.raOf p t), [letterPiece Dd rail p t 0 false])]
        else match coreOf l with
          | some (.sl _) =>
              [(offW + inWords NT (Dd.words p) l (Dd.raOf p s) (Dd.raOf p t),
                [.inr (Dd.raOf p t, true, 0,
                    ((Dd.segsAt p (Dd.raOf p t)).length - (Dd.segsAt p (Dd.raOf p s)).length) / 2, true),
                  .inr (Dd.raOf p t, false, (Dd.segsAt p (Dd.raOf p t)).length -
                    ((Dd.segsAt p (Dd.raOf p t)).length - (Dd.segsAt p (Dd.raOf p s)).length) / 2,
                    (Dd.segsAt p (Dd.raOf p t)).length, true)])]
          | some (.dl _) =>
              [(offW + inWords NT (Dd.words p) l (Dd.raOf p s) (Dd.raOf p t),
                (List.range (Dd.segsAt p (Dd.raOf p t)).length).flatMap fun j =>
                  [letterPiece Dd rail p t j false, letterPiece Dd rail p t j true, letterPiece Dd rail p t j true,
                    letterPiece Dd rail p t j false])]
          | _ => ((X.table l (portWordAt (Dd.words p) (Dd.raOf p s, false))
              (portWordAt (Dd.words p) (Dd.raOf p t, false))).map fun e =>
                (offW + inWords NT (Dd.words p) l (Dd.raOf p s) (Dd.raOf p t),
                  [(.inl (zeroSel hpos (SymPlGH.Evaluation.Odd.Record.Expr.readLetters e)) : RawPiece R)])).toList
      else []
  | .identity _, _ => []
  | .cup w, offW => [(offW, [.inr (Dd.raOf p w, true, 0, (Dd.segsAt p (Dd.raOf p w)).length, true),
      .inr (Dd.raOf p w, false, 0, (Dd.segsAt p (Dd.raOf p w)).length, true)])]
  | .cap w, offW => if railWord rail (portWordAt (Dd.words p) (Dd.raOf p w, false)) then [] else
      [(offW + 4 * (Dd.cutsAt p w).length, [.inr (Dd.raOf p w, false, 0, (Dd.segsAt p (Dd.raOf p w)).length, true),
        .inr (Dd.raOf p w, true, 0, (Dd.segsAt p (Dd.raOf p w)).length, true)])]
  | .comp f g, offW => passPieces f offW ++
      passPieces g (offW + wordCount (recipeC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) f))
  | .tensor f g, offW => passPieces f offW ++
      passPieces g (offW + wordCount (recipeC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) f))

/-- **The pieces read at the inputs of the transports of an owner recipe** (as `passInputSegs`): the source word of a
transport, read forward. -/
def passInputPieces : SymPlGH.Record.Direct.Expr → ℕ → List (ℕ × RawPiece R)
  | .coupon l s t, offW =>
      if NT.listOne l = true ∧ l = transportLabel then
        [(offW + inWords NT (Dd.words p) l (Dd.raOf p s) (Dd.raOf p t),
          .inr (Dd.raOf p s, true, 0, (Dd.segsAt p (Dd.raOf p s)).length, true))]
      else []
  | .identity _, _ => []
  | .cup _, _ => []
  | .cap _, _ => []
  | .comp f g, offW => passInputPieces f offW ++
      passInputPieces g (offW + wordCount (recipeC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) f))
  | .tensor f g, offW => passInputPieces f offW ++
      passInputPieces g (offW + wordCount (recipeC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) f))

/-- The prefix sums of the lengths of runs, before each run. -/
def runStarts : ℕ → List Run → List ℕ
  | _, [] => []
  | c, a :: rs => c :: runStarts (c + a.2.1) rs

/-- **The pieces of the exposed ends of a port**, in the reading of the port: one stretch of the word of the port per
run of the port cut at the blocks of the owners. -/
def portPieces (q : ℕ × Bool) : List (RawPiece R) :=
  match portVertex p q with
  | some vk => ((portRunsCut rail p vk.1 vk.2).zip (runStarts 0 (portRunsCut rail p vk.1 vk.2))).map fun x =>
      .inr (Dd.addrOf p q.1, !q.2, x.2, x.2 + x.1.2.1, true)
  | none => []

/-- **The mirror of a piece**: the same letters read in the other orientation of a word of length `n`. -/
def mirrorPiece (n : ℕ) : RawPiece R → RawPiece R
  | .inl s => .inl s
  | .inr (w, b, s, e, f) => .inr (w, !b, n - e, n - s, f)

/-- **The pieces read at an origin of a key**: those of the word node of an owner; at the cup and the cap of a
rotation the pieces of the port mirrored and reversed, then in order; at the cap of a ribbon the pieces of its two
ports in order. -/
def originPieces : KeyOrigin → List (KeyPiece R)
  | .word v k =>
      match (vertexAt p v).1 with
      | .inr r => numberPieces 0 (((passPieces X NT Dd hpos transportLabel coreOf rail p r 0).lookup k).getD [])
      | .inl _ => []
  | .rotCup q _ => numberPieces 0 (((portPieces Dd rail p q).map (mirrorPiece (portLen p q))).reverse ++
      portPieces Dd rail p q)
  | .rotCap q _ => numberPieces 0 (((portPieces Dd rail p q).map (mirrorPiece (portLen p q))).reverse ++
      portPieces Dd rail p q)
  | .ribCap q₀ _ q₁ _ => numberPieces 0 (portPieces Dd rail p q₀ ++ portPieces Dd rail p q₁)

/-- **The pieces read at the input of an origin**: the source word of the transport at a word node of an owner. -/
def inputPieces : KeyOrigin → List (KeyPiece R)
  | .word v k =>
      match (vertexAt p v).1 with
      | .inr r => numberPieces 0 (((passInputPieces NT Dd transportLabel p r 0).lookup k).toList)
      | .inl _ => []
  | _ => []

end Owner

/-! ## The pieces of a leaf from numbers -/

section Ctx

variable {L : ExactFieldPresentation} {R : RecordDatum L} (rail0 : Bool) (c : JCtx) (ra : ℕ → ℕ)

/-- **The piece of one letter of a word, from numbers** (`letterPiece`): the letter carries a part when the count of
letters off the rails grows across it; past the end of the word, when the letter `(0, false)` is off the rails. -/
def letterPieceK (t j : ℕ) (d : Bool) : RawPiece R :=
  if d then .inr (ra t, false, c.len t - 1 - j, c.len t - j,
      if j < c.len t then decide (prefOff c.1 t (j + 1) ≠ prefOff c.1 t j) else !rail0)
  else .inr (ra t, true, j, j + 1, if j < c.len t then decide (prefOff c.1 t (j + 1) ≠ prefOff c.1 t j) else !rail0)

/-- The literal letters of a list of segments. -/
def litsOf : List (ReadSeg R) → SelWord R := List.filterMap fun
  | .lit s => some s
  | .run _ _ _ _ _ => none

variable (listOne : ℕ → Bool) (kd : ℕ → ℕ) (tl : ℕ) (xt : List ((ℕ × (Word × Word)) × List (ReadSeg R)))
  (bw K : ℕ) (wins : List WInfo) (wct : List (ℕ × ℕ)) (inw : ℕ → ℕ → ℕ → ℕ)

/-- **The pieces at the word nodes of a leaf at an offset, from numbers** (`passPieces`). -/
def leafPiecesK (o : ℕ) : Recipe → List (ℕ × List (RawPiece R))
  | .coupon l s t =>
      if listOne l then
        if l = tl then [(o + inw l s t, [letterPieceK rail0 c ra t 0 false])]
        else if kd l = 1 then
          [(o + inw l s t, [.inr (ra t, true, 0, (c.len t - c.len s) / 2, true),
            .inr (ra t, false, c.len t - (c.len t - c.len s) / 2, c.len t, true)])]
        else if kd l = 2 then
          [(o + inw l s t, ((List.range K).filter fun j => decide (j < c.len t)).flatMap fun j =>
            [letterPieceK rail0 c ra t j false, letterPieceK rail0 c ra t j true, letterPieceK rail0 c ra t j true,
              letterPieceK rail0 c ra t j false])]
        else ((xt.lookup (l, (winWord bw wins s, winWord bw wins t))).map fun segs =>
          (o + inw l s t, [(.inl (litsOf segs) : RawPiece R)])).toList
      else []
  | .identity _ => []
  | .cup w => [(o, [.inr (ra w, true, 0, c.len w, true), .inr (ra w, false, 0, c.len w, true)])]
  | .cap w => if c.len w ≠ 0 ∧ c.cnt w = 0 then [] else
      [(o + wcL wct (.cap w) - 1, [.inr (ra w, false, 0, c.len w, true), .inr (ra w, true, 0, c.len w, true)])]
  | .comp _ _ => []
  | .tensor _ _ => []

/-- **The piece at the input of a leaf at an offset, from numbers** (`passInputPieces`). -/
def leafInPiecesK (o : ℕ) : Recipe → List (ℕ × RawPiece R)
  | .coupon l s t =>
      if listOne l = true ∧ l = tl then [(o + inw l s t, .inr (ra s, true, 0, c.len s, true))] else []
  | .identity _ => []
  | .cup _ => []
  | .cap _ => []
  | .comp _ _ => []
  | .tensor _ _ => []

end Ctx

/-! ## The pieces of a leaf from numbers are the pieces of the leaf -/

section Eq

variable {L : ExactFieldPresentation} {R : RecordDatum L} {X : CompressedExpansion R.signature}
  {NT : NodeTables R.signature} {Dd : ReplayDeco} {hpos : ∀ a, 0 < R.readerCount a} {transportLabel : ℕ}
  {coreOf : ℕ → Option CoreKind} {rail : Letter → Bool} {p : MacroState}

variable (X NT Dd hpos transportLabel coreOf rail p) in
/-- **The pieces at the word nodes of a subrecipe are those of its leaves**, each at its offset. -/
theorem passPieces_leaves : ∀ (r' : Recipe) (offW : ℕ),
    passPieces X NT Dd hpos transportLabel coreOf rail p r' offW =
      (withOffs (wcR NT Dd p) (leavesOf r') offW).flatMap fun eo =>
        passPieces X NT Dd hpos transportLabel coreOf rail p eo.1 eo.2
  | .coupon _ _ _, _ => by simp [leavesOf, withOffs]
  | .identity _, _ => by simp [leavesOf, withOffs]
  | .cup _, _ => by simp [leavesOf, withOffs]
  | .cap _, _ => by simp [leavesOf, withOffs]
  | .comp f g, offW => by
      rw [show leavesOf (.comp f g) = leavesOf f ++ leavesOf g from rfl, withOffs_append, List.flatMap_append,
        ← passPieces_leaves f offW, ← wordCount_recipeC_leaves, ← passPieces_leaves g]
      rfl
  | .tensor f g, offW => by
      rw [show leavesOf (.tensor f g) = leavesOf f ++ leavesOf g from rfl, withOffs_append, List.flatMap_append,
        ← passPieces_leaves f offW, ← wordCount_recipeC_leaves, ← passPieces_leaves g]
      rfl

variable (NT Dd transportLabel p) in
/-- **The pieces at the inputs of a subrecipe are those of its leaves**, each at its offset. -/
theorem passInputPieces_leaves : ∀ (r' : Recipe) (offW : ℕ),
    passInputPieces NT Dd transportLabel p (R := R) r' offW =
      (withOffs (wcR NT Dd p) (leavesOf r') offW).flatMap fun eo =>
        passInputPieces NT Dd transportLabel p (R := R) eo.1 eo.2
  | .coupon _ _ _, _ => by simp [leavesOf, withOffs]
  | .identity _, _ => by simp [leavesOf, withOffs]
  | .cup _, _ => by simp [leavesOf, withOffs]
  | .cap _, _ => by simp [leavesOf, withOffs]
  | .comp f g, offW => by
      rw [show leavesOf (.comp f g) = leavesOf f ++ leavesOf g from rfl, withOffs_append, List.flatMap_append,
        ← passInputPieces_leaves f offW, ← wordCount_recipeC_leaves, ← passInputPieces_leaves g]
      rfl
  | .tensor f g, offW => by
      rw [show leavesOf (.tensor f g) = leavesOf f ++ leavesOf g from rfl, withOffs_append, List.flatMap_append,
        ← passInputPieces_leaves f offW, ← wordCount_recipeC_leaves, ← passInputPieces_leaves g]
      rfl

/-- **The piece of a letter from numbers is the piece of the letter.** -/
theorem letterPieceK_eq (hrail : ∀ a, rail (dualLetter a) = rail a) (r : Recipe) {ra : ℕ → ℕ} {t : ℕ}
    (hra : ra t = Dd.raOf p t) (hseg : (Dd.segsAt p (Dd.raOf p t)).length = (p.1.1.word t).length) (j : ℕ)
    (d : Bool) :
    letterPieceK (R := R) (rail (0, false)) (ctxOf rail p.1.1 r) ra t j d = letterPiece Dd rail p t j d := by
  have hflag : (if j < (ctxOf rail p.1.1 r).len t then
      decide (prefOff (ctxOf rail p.1.1 r).1 t (j + 1) ≠ prefOff (ctxOf rail p.1.1 r).1 t j) else !rail (0, false)) =
      !rail (Expr.letterOf p.1.1 (t, j)) := by
    rw [ctx_len]
    by_cases hj : j < (p.1.1.word t).length
    · simp only [hj, ↓reduceIte]
      have hpre : prefOff (ctxOf rail p.1.1 r).1 t (j + 1) =
          prefOff (ctxOf rail p.1.1 r).1 t j + if rail (p.1.1.word t)[j] then 0 else 1 := by
        show prefOff (railDeco rail p.1.1) t (j + 1) = prefOff (railDeco rail p.1.1) t j + _
        rw [prefOff_eq hrail, prefOff_eq hrail, List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some,
          List.countP_append, List.countP_singleton]
        cases rail (p.1.1.word t)[j] <;> rfl
      rw [hpre, Expr.letterOf_eq (ws := p.1.1) hj]
      cases rail (p.1.1.word t)[j] <;> simp
    · simp only [hj, ↓reduceIte]
      have hl : Expr.letterOf p.1.1 (t, j) = (0, false) := by
        unfold Expr.letterOf
        exact List.getD_eq_default _ _ (Nat.le_of_not_lt hj)
      rw [hl]
  unfold letterPieceK letterPiece
  rw [hflag, ctx_len, hra, hseg]

/-- The literals of a word of literal segments are the word. -/
theorem litsOf_map_lit : ∀ s : SelWord R, litsOf (s.map ReadSeg.lit) = s
  | [] => rfl
  | x :: s => by
      rw [List.map_cons, litsOf, List.filterMap_cons]
      exact congrArg (x :: ·) (litsOf_map_lit s)

/-- **The pieces of a leaf from numbers are its pieces**, under the agreement of the data with the state of
`leafSegsK_eq`, the table of addresses giving the addresses of the words of the recipe. -/
theorem leafPiecesK_eq (hrail : ∀ a, rail (dualLetter a) = rail a) {r : Recipe}
    {listOne : ℕ → Bool} (hL : ∀ l, listOne l = NT.listOne l) {kd : ℕ → ℕ} (hkd : ∀ l, kd l = coreKindCode (coreOf l))
    {xt : List ((ℕ × (Word × Word)) × List (ReadSeg R))} {bw K : ℕ} {wct : List (ℕ × ℕ)} {ra : ℕ → ℕ}
    (hra : ∀ a ∈ r.addresses, ra a = Dd.raOf p a)
    (hseg : ∀ a ∈ r.addresses, (Dd.segsAt p (Dd.raOf p a)).length = (p.1.1.word a).length)
    (hwd : ∀ a ∈ r.addresses, portWordAt (Dd.words p) (Dd.raOf p a, false) = p.1.1.word a)
    (htab : ∀ l s t, Expr.coupon l s t ∈ leavesOf r → NT.listOne l = true → l ≠ transportLabel →
      coreKindCode (coreOf l) = 0 → (p.1.1.word s).length ≤ bw ∧ (p.1.1.word t).length ≤ bw ∧
        xt.lookup (l, (p.1.1.word s, p.1.1.word t)) = (X.table l (p.1.1.word s) (p.1.1.word t)).map fun e =>
          (zeroSel hpos (SymPlGH.Evaluation.Odd.Record.Expr.readLetters e)).map ReadSeg.lit)
    (hK : ∀ l s t, Expr.coupon l s t ∈ leavesOf r → coreKindCode (coreOf l) = 2 → (p.1.1.word t).length ≤ K)
    (hwc : ∀ w, Expr.cap w ∈ leavesOf r → (wct.lookup w).getD 0 = 4 * (Dd.cutsAt p w).length + 1)
    {inw : ℕ → ℕ → ℕ → ℕ}
    (hinw : ∀ l s t, Expr.coupon l s t ∈ leavesOf r → inw l s t = inWords NT (Dd.words p) l (Dd.raOf p s) (Dd.raOf p t))
    {e : Recipe} (he : e ∈ leavesOf r) (o : ℕ) :
    leafPiecesK (rail (0, false)) (ctxOf rail p.1.1 r) ra listOne kd transportLabel xt bw K (windowsOf bw p.1.1) wct
        inw o e =
      passPieces X NT Dd hpos transportLabel coreOf rail p e o := by
  have hadd := addresses_of_mem_leavesOf he
  cases e with
  | coupon l s t =>
      have hs : s ∈ r.addresses := hadd s (by simp [Expr.addresses])
      have ht : t ∈ r.addresses := hadd t (by simp [Expr.addresses])
      simp only [leafPiecesK, passPieces]
      rw [hL l, hinw l s t he]
      by_cases hl1 : NT.listOne l = true
      · rw [ite_eq_left hl1, ite_eq_left hl1]
        by_cases htl : l = transportLabel
        · rw [ite_eq_left htl, ite_eq_left htl, letterPieceK_eq hrail r (hra t ht) (hseg t ht) 0 false]
        · rw [ite_eq_right htl, ite_eq_right htl, hkd l]
          have hgen : coreKindCode (coreOf l) = 0 →
              ((xt.lookup (l, (winWord bw (windowsOf bw p.1.1) s, winWord bw (windowsOf bw p.1.1) t))).map
                fun segs => (o + inWords NT (Dd.words p) l (Dd.raOf p s) (Dd.raOf p t),
                  [(.inl (litsOf segs) : RawPiece R)])).toList =
              ((X.table l (portWordAt (Dd.words p) (Dd.raOf p s, false))
                (portWordAt (Dd.words p) (Dd.raOf p t, false))).map fun e =>
                  (o + inWords NT (Dd.words p) l (Dd.raOf p s) (Dd.raOf p t),
                    [(.inl (zeroSel hpos (SymPlGH.Evaluation.Odd.Record.Expr.readLetters e)) : RawPiece R)])).toList :=
              by
            intro h0
            obtain ⟨hs', ht', hx⟩ := htab l s t he hl1 htl h0
            rw [winWord_eq hs', winWord_eq ht', hx, hwd s hs, hwd t ht, Option.map_map]
            congr 2
            funext e
            simp only [Function.comp_apply, litsOf_map_lit]
          cases hco : coreOf l with
          | none =>
              have := hgen (by rw [hco]; rfl)
              simpa [coreKindCode] using this
          | some k =>
              cases k with
              | cl sg ch =>
                  have := hgen (by rw [hco]; rfl)
                  simpa [coreKindCode] using this
              | cu sg =>
                  have := hgen (by rw [hco]; rfl)
                  simpa [coreKindCode] using this
              | dp sg =>
                  have := hgen (by rw [hco]; rfl)
                  simpa [coreKindCode] using this
              | sl sg =>
                  simp only [coreKindCode, ↓reduceIte, ctx_len, hseg s hs, hseg t ht, hra t ht]
              | dl sg =>
                  have hKt := hK l s t he (by rw [hco]; rfl)
                  simp only [coreKindCode, OfNat.ofNat_ne_one, ↓reduceIte, ctx_len, hseg t ht,
                    range_filter_lt hKt]
                  congr 2
                  refine List.flatMap_congr fun j _ => ?_
                  rw [letterPieceK_eq hrail r (hra t ht) (hseg t ht), letterPieceK_eq hrail r (hra t ht) (hseg t ht)]
      · rw [ite_eq_right hl1, ite_eq_right hl1]
  | identity w => rfl
  | cup w =>
      have hw : w ∈ r.addresses := hadd w (by simp [Expr.addresses])
      simp only [leafPiecesK, passPieces, ctx_len, hseg w hw, hra w hw]
  | cap w =>
      have hw : w ∈ r.addresses := hadd w (by simp [Expr.addresses])
      simp only [leafPiecesK, passPieces, wcL, hwc w he, ctx_len, hseg w hw, hra w hw, hwd w hw]
      have hiff := railWord_iff_counts (rail := rail) (p.1.1.word w)
      rw [← ctx_cnt (ws := p.1.1) r hrail] at hiff
      by_cases hrw : railWord rail (p.1.1.word w) = true
      · rw [ite_eq_left hrw, ite_eq_left (hiff.mp hrw)]
      · rw [ite_eq_right hrw, ite_eq_right (fun h => hrw (hiff.mpr h)),
          show o + (4 * (Dd.cutsAt p w).length + 1) - 1 = o + 4 * (Dd.cutsAt p w).length by omega]
  | comp f g => exact absurd he not_comp_mem_leavesOf
  | tensor f g => exact absurd he not_tensor_mem_leavesOf

/-- **The piece at the input of a leaf from numbers is its piece.** -/
theorem leafInPiecesK_eq {r : Recipe} {listOne : ℕ → Bool} (hL : ∀ l, listOne l = NT.listOne l) {ra : ℕ → ℕ}
    (hra : ∀ a ∈ r.addresses, ra a = Dd.raOf p a)
    (hseg : ∀ a ∈ r.addresses, (Dd.segsAt p (Dd.raOf p a)).length = (p.1.1.word a).length)
    {inw : ℕ → ℕ → ℕ → ℕ}
    (hinw : ∀ l s t, Expr.coupon l s t ∈ leavesOf r → inw l s t = inWords NT (Dd.words p) l (Dd.raOf p s) (Dd.raOf p t))
    {e : Recipe} (he : e ∈ leavesOf r) (o : ℕ) :
    leafInPiecesK (R := R) (ctxOf rail p.1.1 r) ra listOne transportLabel inw o e =
      passInputPieces NT Dd transportLabel p e o := by
  have hadd := addresses_of_mem_leavesOf he
  cases e with
  | coupon l s t =>
      have hs : s ∈ r.addresses := hadd s (by simp [Expr.addresses])
      simp only [leafInPiecesK, passInputPieces, hL l, ctx_len, hseg s hs, hra s hs, hinw l s t he]
  | identity _ => rfl
  | cup _ => rfl
  | cap _ => rfl
  | comp f g => exact absurd he not_comp_mem_leavesOf
  | tensor f g => exact absurd he not_tensor_mem_leavesOf

end Eq

/-! ## The pieces of an owner, of a port and of an origin from numbers -/

section OriginDefs

variable {L : ExactFieldPresentation} {R : RecordDatum L} (rail : Letter → Bool) (p : MacroState) (ra ad : ℕ → ℕ)
  (listOne : ℕ → Bool) (kd : ℕ → ℕ) (tl : ℕ) (xt : List ((ℕ × (Word × Word)) × List (ReadSeg R))) (bw K : ℕ)
  (wct iwt : List (ℕ × ℕ))

/-- **The pieces at the word nodes of an owner recipe, from numbers**: those of its leaves at their offsets. -/
def ownerPiecesK (rail0 : Bool) (c : JCtx) (wins : List WInfo) (r : Recipe) : List (ℕ × List (RawPiece R)) :=
  (withOffs (wcL wct) (leavesOf r) 0).flatMap fun eo =>
    leafPiecesK rail0 c ra listOne kd tl xt bw K wins wct (fun _ _ t => (iwt.lookup t).getD 0) eo.2 eo.1

/-- **The pieces at the inputs of an owner recipe, from numbers.** -/
def ownerInPiecesK (c : JCtx) (r : Recipe) : List (ℕ × RawPiece R) :=
  (withOffs (wcL wct) (leavesOf r) 0).flatMap fun eo =>
    leafInPiecesK c ra listOne tl (fun _ _ t => (iwt.lookup t).getD 0) eo.2 eo.1

/-- **The pieces of the exposed ends of a port, from numbers** (`portPieces`): the runs of the port cut at the blocks
of the owners from the counts and the lengths, at the address `ad` of the word of the port. -/
def portPiecesC (q : ℕ × Bool) : List (RawPiece R) :=
  match portVertex p q with
  | some vk => ((refineRuns (blockBoundsC rail p) (portRunsC rail p vk.1 vk.2)).zip
      (runStarts 0 (refineRuns (blockBoundsC rail p) (portRunsC rail p vk.1 vk.2)))).map fun x =>
        .inr (ad q.1, !q.2, x.2, x.2 + x.1.2.1, true)
  | none => []

/-- **The pieces at an origin of a key, from numbers** (`originPieces`). -/
def originPiecesC : KeyOrigin → List (KeyPiece R)
  | .word v k =>
      match (vertexAt p v).1 with
      | .inr r => numberPieces 0 (((ownerPiecesK ra listOne kd tl xt bw K wct iwt (rail (0, false))
          (ctxOf rail p.1.1 r) (windowsOf bw p.1.1) r).lookup k).getD [])
      | .inl _ => []
  | .rotCup q _ => numberPieces 0 (((portPiecesC rail p ad q).map (mirrorPiece (portLen p q))).reverse ++
      portPiecesC rail p ad q)
  | .rotCap q _ => numberPieces 0 (((portPiecesC rail p ad q).map (mirrorPiece (portLen p q))).reverse ++
      portPiecesC rail p ad q)
  | .ribCap q₀ _ q₁ _ => numberPieces 0 (portPiecesC rail p ad q₀ ++ portPiecesC rail p ad q₁)

/-- **The pieces at the input of an origin, from numbers** (`inputPieces`). -/
def inputPiecesC : KeyOrigin → List (KeyPiece R)
  | .word v k =>
      match (vertexAt p v).1 with
      | .inr r => numberPieces 0 (((ownerInPiecesK ra listOne tl wct iwt (ctxOf rail p.1.1 r) r).lookup k).toList)
      | .inl _ => []
  | _ => []

end OriginDefs

section OriginEq

variable {L : ExactFieldPresentation} {R : RecordDatum L} {X : CompressedExpansion R.signature}
  {NT : NodeTables R.signature} {Dd : ReplayDeco} {hpos : ∀ a, 0 < R.readerCount a} {transportLabel : ℕ}
  {coreOf : ℕ → Option CoreKind} {rail : Letter → Bool} {p : MacroState} {r : Recipe}
  {xt : List ((ℕ × (Word × Word)) × List (ReadSeg R))} {bw K : ℕ} {wct iwt : List (ℕ × ℕ)} {ra ad : ℕ → ℕ}

/-- **The pieces at the word nodes of an owner from numbers are its pieces.** -/
theorem ownerPiecesK_eq (hrail : ∀ a, rail (dualLetter a) = rail a)
    {listOne : ℕ → Bool} (hL : ∀ l, listOne l = NT.listOne l) {kd : ℕ → ℕ} (hkd : ∀ l, kd l = coreKindCode (coreOf l))
    (hF : KeySegFacts X NT Dd hpos transportLabel coreOf p xt bw K wct iwt r)
    (hra : ∀ a ∈ r.addresses, ra a = Dd.raOf p a) :
    ownerPiecesK ra listOne kd transportLabel xt bw K wct iwt (rail (0, false)) (ctxOf rail p.1.1 r)
        (windowsOf bw p.1.1) r =
      passPieces X NT Dd hpos transportLabel coreOf rail p r 0 := by
  rw [passPieces_leaves, ownerPiecesK, withOffs_congr (wcL_eq_of hF)]
  refine List.flatMap_congr fun eo heo => ?_
  exact leafPiecesK_eq hrail hL hkd hra hF.seg hF.words hF.table hF.leaf hF.caps hF.inputs (fst_mem_withOffs heo) eo.2

/-- **The pieces at the inputs of an owner from numbers are its pieces.** -/
theorem ownerInPiecesK_eq {listOne : ℕ → Bool} (hL : ∀ l, listOne l = NT.listOne l)
    (hF : KeySegFacts X NT Dd hpos transportLabel coreOf p xt bw K wct iwt r)
    (hra : ∀ a ∈ r.addresses, ra a = Dd.raOf p a) :
    ownerInPiecesK (R := R) ra listOne transportLabel wct iwt (ctxOf rail p.1.1 r) r =
      passInputPieces NT Dd transportLabel p r 0 := by
  rw [passInputPieces_leaves, ownerInPiecesK, withOffs_congr (wcL_eq_of hF)]
  refine List.flatMap_congr fun eo heo => ?_
  exact leafInPiecesK_eq hL hra hF.seg hF.inputs (fst_mem_withOffs heo) eo.2

/-- **The pieces of the exposed ends of a port from numbers are its pieces.** -/
theorem portPieces_eqC (hrail : ∀ a, rail (dualLetter a) = rail a) (hpr : PortsOff rail p)
    (had : ∀ e, ad e = Dd.addrOf p e) (q : ℕ × Bool) :
    portPieces (R := R) Dd rail p q = portPiecesC rail p ad q := by
  unfold portPieces portPiecesC portRunsCut
  cases portVertex p q with
  | none => rfl
  | some vk =>
      dsimp only
      rw [portRuns_eqC hrail hpr, blockBounds_eqC hrail hpr, had]

/-- **The pieces at an origin from numbers are its pieces**, when the data agree with every owner recipe and the
tables of addresses give the addresses of the decorated replay. -/
theorem originPieces_eqC (hrail : ∀ a, rail (dualLetter a) = rail a) (hpr : PortsOff rail p)
    {listOne : ℕ → Bool} (hL : ∀ l, listOne l = NT.listOne l) {kd : ℕ → ℕ}
    (hkd : ∀ l, kd l = coreKindCode (coreOf l))
    (hfacts : ∀ v r, (vertexAt p v).1 = .inr r → KeySegFacts X NT Dd hpos transportLabel coreOf p xt bw K wct iwt r)
    (hra : ∀ a, ra a = Dd.raOf p a) (had : ∀ e, ad e = Dd.addrOf p e) (o : KeyOrigin) :
    originPieces X NT Dd hpos transportLabel coreOf rail p o =
      originPiecesC rail p ra ad listOne kd transportLabel xt bw K wct iwt o := by
  cases o with
  | word v k =>
      dsimp only [originPieces, originPiecesC]
      cases hvt : (vertexAt p v).1 with
      | inl c => rfl
      | inr r =>
          dsimp only
          rw [ownerPiecesK_eq hrail hL hkd (hfacts v r hvt) fun a _ => hra a]
  | rotCup q P => simp only [originPieces, originPiecesC, portPieces_eqC hrail hpr had]
  | rotCap q P => simp only [originPieces, originPiecesC, portPieces_eqC hrail hpr had]
  | ribCap q₀ P₀ q₁ P₁ => simp only [originPieces, originPiecesC, portPieces_eqC hrail hpr had]

/-- **The pieces at the input of an origin from numbers are its pieces.** -/
theorem inputPieces_eqC {listOne : ℕ → Bool} (hL : ∀ l, listOne l = NT.listOne l)
    (hfacts : ∀ v r, (vertexAt p v).1 = .inr r → KeySegFacts X NT Dd hpos transportLabel coreOf p xt bw K wct iwt r)
    (hra : ∀ a, ra a = Dd.raOf p a) (o : KeyOrigin) :
    inputPieces (R := R) NT Dd transportLabel p o = inputPiecesC rail p ra listOne transportLabel wct iwt o := by
  cases o with
  | word v k =>
      dsimp only [inputPieces, inputPiecesC]
      cases hvt : (vertexAt p v).1 with
      | inl c => rfl
      | inr r =>
          dsimp only
          rw [ownerInPiecesK_eq hL (hfacts v r hvt) fun a _ => hra a]
  | rotCup q P => rfl
  | rotCap q P => rfl
  | ribCap q₀ P₀ q₁ P₁ => rfl

end OriginEq

end CutGraph

end SymPlGH.Record.Direct
