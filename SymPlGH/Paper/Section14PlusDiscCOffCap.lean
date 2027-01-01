module

public import SymPlGH.Paper.Section14PlusDiscCOffFamP
public import SymPlGH.Paper.Section14PlusDiscFamilyOffConcrete

/-!
# The coordinates of the readers of a pairing, from the first token of its disc (proof of Lemma 14.36)

The coordinates `plusCapV` of the readers of a pairing at the position `q` are the read slots of the word of its cap (a
closing, or a rotation of one letter) or the coordinates `rotCoords` of the readers of the expanded pairing of a
rotation, shifted by `offAt E q`, the number of labels of the paired disc and that of the identities of `Lw`. The read
slots are `3 i + 2` and the coordinates of the rotation are a polynomial in the number of letters and the index
(`coRotAt`, `rotCoords_getD`); which of the two, and the numbers of letters, are read off the first token of the disc:
its part keeps its cap, or omits the cap of a rotation on a spelled string (`coCapM`). So `plusCapV` is a function of
the first token and of `offAt` and `subArity` (`coCapLen`, `coCapAt`, `plusCapV_tok`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct (readsOn readsSlots readCap wordCap letterCapOf Letter Word dualLetter portWordAt CExpr
  WordProgram CToken capTok length_readsSlots)
open SymPlGH.Record.Direct.CoreProg (wordLens)

/-! ## The coordinates of the readers of a rotation -/

section Arith

/-- The sum of `4 m + 12` over `m ≤ n`, plus twelve. -/
def coT (n : ℕ) : ℕ := 2 * (n * n) + 14 * n + 12

/-- The sum of `4 m + 12` over `m < a`, plus twelve. -/
def coU (a : ℕ) : ℕ := 2 * (a * a) + 10 * a

/-- The coordinate of the dual reader of the letter inserted at the level `L`. -/
def coFL (L : ℕ) : ℕ := if L = 1 then 3 else 2 * L + 3

/-- The coordinate of the reader of the letter inserted at the level `L`. -/
def coGL (L : ℕ) : ℕ := if L = 1 then 6 else 2 * L + 6

/-- **The coordinate `i` of the readers of the expanded pairing of a rotation of `n` letters.** -/
def coRotAt (n i : ℕ) : ℕ :=
  if i < n then coFL (i + 1) + (coT n - coU (i + 2)) else coGL (2 * n - i) + (coT n - coU (2 * n - i + 1))

theorem coT_succ (m : ℕ) : coT (m + 1) = coT m + (4 * (m + 1) + 12) := by
  unfold coT; ring

theorem coU_le_coT {a m : ℕ} (h : a ≤ m + 1) : coU a ≤ coT m := by
  unfold coU coT; nlinarith

theorem coSh_succ {a m : ℕ} (h : a ≤ m + 1) : coT (m + 1) - coU a = coT m - coU a + (4 * (m + 1) + 12) := by
  have := coU_le_coT h
  rw [coT_succ]; omega

theorem coSh_self (n : ℕ) : coT n - coU (n + 1) = 0 := by
  unfold coT coU; ring_nf; omega

end Arith

section Lists

variable {n : ℕ} {S : CouponSignature n}

theorem arity_leafIdent : ∀ w : List (Fin n), Expr.arity (leafIdent S w) = coIdAr w.length
  | [] => rfl
  | [_] => rfl
  | _ :: b :: w => by
      have ih := arity_leafIdent (b :: w)
      simp only [leafIdent, Expr.arity, ih, coIdAr, List.length_cons]
      simp
      omega

theorem getD_map_add (l : List ℕ) (k i : ℕ) (h : i < l.length) : (l.map (· + k)).getD i 0 = l.getD i 0 + k := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  rfl

theorem readsSlots_getD : ∀ (w : List (Fin n)) (i : ℕ), i < w.length → (readsSlots w).getD i 0 = 3 * i + 2
  | [], _, h => by simp at h
  | _ :: w, 0, _ => by simp [readsSlots]
  | _ :: w, i + 1, h => by
      have hi : i < (readsSlots w).length := by rw [length_readsSlots]; simpa using h
      have ih := readsSlots_getD w i (by simpa using h)
      rw [readsSlots, List.getD_cons_succ, getD_map_add _ _ _ hi, ih]
      omega

theorem pairFront_getD (k : ℕ) (fr cs : List ℕ) (hk : k ≤ fr.length) (i : ℕ) :
    (pairFront k fr cs).getD i 0 =
      if i < k then fr.getD i 0 else if i < k + cs.length then cs.getD (i - k) 0 else fr.getD (i - cs.length) 0 := by
  unfold pairFront
  simp only [List.getD_eq_getElem?_getD]
  have htk : (fr.take k).length = k := by simp [hk]
  split_ifs with h1 h2
  · rw [List.getElem?_append_left (by omega), List.getElem?_take_of_lt h1]
  · rw [List.getElem?_append_right (by omega), htk, List.getElem?_append_left (by omega)]
  · rw [List.getElem?_append_right (by omega), htk, List.getElem?_append_right (by omega), List.getElem?_drop]
    congr 2; omega

end Lists

section Rotate

variable {L : PlanarCounting.Statement.ExactFieldPresentation} (D₀ : RecordDatum L) (lo : Letter → Fin D₀.letters)
  (hdual : ∀ a, lo (dualLetter a) = D₀.dual (lo a))

theorem arity_readCap_single (x : Letter) : Expr.arity (readCap lo (letterCapOf lo hdual) [x]) = 15 := by
  rw [coAr_readCap]; rfl

/-- **The coordinates of the readers of the expanded pairing of a rotation**, by their number of letters. -/
theorem rotCoords_getD : ∀ (Y : Word) (i : ℕ), i < 2 * Y.length → (rotCoords D₀ lo hdual Y).getD i 0 = coRotAt Y.length i
  | [], _, h => by simp at h
  | [x], i, h => by
      simp only [List.length_cons, List.length_nil] at h
      have e : rotCoords D₀ lo hdual [x] = [3, 6] := by
        simp [rotCoords, readsSlots, WordNode.dualWord]
      rw [e]
      rcases i with _ | _ | i
      · simp [coRotAt, coFL, coT, coU]
      · simp [coRotAt, coGL, coT, coU]
      · omega
  | x :: y :: Y, i, h => by
      obtain ⟨m, hym⟩ : ∃ m, (y :: Y).length = m := ⟨_, rfl⟩
      have ih := rotCoords_getD (y :: Y)
      rw [hym] at ih
      have hm1 : 1 ≤ m := by rw [← hym]; simp
      have hd : (WordNode.dualWord (y :: Y)).length = m := by rw [← hym]; simp [WordNode.dualWord]
      have hS : 1 + Expr.arity (Expr.tensor (leafIdent D₀.signature ((WordNode.dualWord (y :: Y)).map lo))
          (Expr.tensor (readCap lo (letterCapOf lo hdual) [x]) (leafIdent D₀.signature ((y :: Y).map lo)))) =
          4 * (m + 1) + 12 := by
        rw [Expr.arity, Expr.arity, arity_leafIdent, arity_leafIdent, arity_readCap_single, List.length_map,
          List.length_map, hd, hym]
        unfold coIdAr; split_ifs <;> omega
      have hA : Expr.arity (leafIdent D₀.signature ((WordNode.dualWord (y :: Y)).map lo)) + 4 = 2 * (m + 1) + 1 := by
        rw [arity_leafIdent, List.length_map, hd, coIdAr]; split_ifs <;> omega
      have hR : (rotCoords D₀ lo hdual (y :: Y)).length = 2 * m := by rw [length_rotCoords, hym]
      have hRS : readsSlots ((WordNode.dualWord [x] ++ [x]).map lo) = [2, 5] := by
        simp [readsSlots, WordNode.dualWord]
      have hlen : (x :: y :: Y).length = m + 1 := by rw [List.length_cons, hym]
      rw [hlen] at h ⊢
      rw [rotCoords, hS, hA, hd, hRS, pairFront_getD _ _ _ (by rw [List.length_map, hR]; omega)]
      simp only [List.map_cons, List.map_nil, List.length_cons, List.length_nil, List.length_map]
      split_ifs with h1 h2
      · rw [getD_map_add _ _ _ (by omega), ih i (by omega)]
        unfold coRotAt
        rw [if_pos (by omega), if_pos (by omega), coSh_succ (by omega)]
        omega
      · rcases (show i - m = 0 ∨ i - m = 1 by omega) with e | e
        · rw [e]
          have hi : i = m := by omega
          subst hi
          unfold coRotAt
          rw [if_pos (by omega), coSh_self, coFL, if_neg (by omega)]
          simp <;> omega
        · rw [e]
          have hi : i = m + 1 := by omega
          subst hi
          unfold coRotAt
          rw [if_neg (by omega), show 2 * (m + 1) - (m + 1) = m + 1 by omega, coSh_self, coGL, if_neg (by omega)]
          simp <;> omega
      · rw [getD_map_add _ _ _ (by omega), ih (i - 2) (by omega)]
        unfold coRotAt
        rw [if_neg (by omega), if_neg (by omega), show 2 * m - (i - 2) = 2 * (m + 1) - i by omega,
          coSh_succ (by omega)]
        omega

end Rotate

/-! ## The readers of a pairing from the first token of its disc -/

section Tok

variable {P : PlusData}

/-- The token of a compressed expression of one token. -/
def ctokNil : CToken := (0, 0, (0, false), (0, false))

/-- **The length of the word of the cap of a pairing**, read off the first token of its disc: at a part keeping a cap
(a closing) the length of the word of the cap, at a part omitting the cap of a rotation of one letter one, nothing
otherwise. -/
def coCapM (lens : List ℕ) (t : DTok P) : Option ℕ :=
  match t.2.2.1 with
  | some sp =>
      match sp.expr with
      | some e => if e.tokens.length = 1 ∧ (e.tokens.headD ctokNil).1 = 5 then
          some (lens.getD (e.tokens.headD ctokNil).2.2.1.1 0) else none
      | none => if wlenL lens sp.src = 2 then some 1 else none
  | none => none

/-- **The number of coordinates of the readers of a pairing**, read off the first token of its disc. -/
def coCapLen (lens : List ℕ) (t : DTok P) : ℕ :=
  match coCapM lens t with
  | some m => 2 * m
  | none => 2 * wlenL lens (t.2.1.getD 2 [])

/-- **The coordinate `i` of the readers of a pairing**, read off the first token of its disc, the coordinate `off` of
the pairing and the number `sub` of labels of its paired disc. -/
def coCapAt (lens : List ℕ) (t : DTok P) (off sub i : ℕ) : ℕ :=
  match coCapM lens t with
  | some _ => 3 * i + 2 + (off + sub + coIdAr (wlenL lens (t.2.1.getD 1 []))) + 4
  | none => coRotAt (wlenL lens (t.2.1.getD 2 [])) i + (off + sub + coIdAr (wlenL lens (t.2.1.getD 1 []))) + 3

theorem tokens_length_pos {n : ℕ} {S : CouponSignature n} : ∀ e : CExpr S, 0 < e.tokens.length
  | .occ _ => by simp [CExpr.tokens]
  | .read _ => by simp [CExpr.tokens]
  | .table _ _ _ => by simp [CExpr.tokens]
  | .identity _ => by simp [CExpr.tokens]
  | .cup _ => by simp [CExpr.tokens]
  | .cap _ => by simp [CExpr.tokens]
  | .select _ => by simp [CExpr.tokens]
  | .comp f g => by simp [CExpr.tokens]
  | .tensor f g => by simp [CExpr.tokens]

/-- **A compressed expression of one token of tag `5` is a cap.** -/
theorem tokens_cap {n : ℕ} {S : CouponSignature n} (e : CExpr S) :
    (e.tokens.length = 1 ∧ (e.tokens.headD ctokNil).1 = 5) ↔ ∃ w, e = .cap w := by
  constructor
  · intro h
    cases e with
    | occ _ => simp [CExpr.tokens, ctokNil] at h
    | read _ => simp [CExpr.tokens, ctokNil] at h
    | table _ _ _ => simp [CExpr.tokens, ctokNil] at h
    | identity _ => simp [CExpr.tokens, ctokNil] at h
    | cup _ => simp [CExpr.tokens, ctokNil] at h
    | cap w => exact ⟨w, rfl⟩
    | select ls => cases ls <;> simp [CExpr.tokens, ctokNil] at h
    | comp f g =>
        have := tokens_length_pos f; have := tokens_length_pos g
        simp [CExpr.tokens] at h; omega
    | tensor f g =>
        have := tokens_length_pos f; have := tokens_length_pos g
        simp [CExpr.tokens] at h; omega
  · rintro ⟨w, rfl⟩
    simp [CExpr.tokens]

variable (Cat : PlusCatalogue P) (ws : WordProgram) (hdual : ∀ a, P.X.letterOf (dualLetter a) = P.R.dual (P.X.letterOf a))

set_option quotPrecheck false
set_option hygiene false
local notation "𝐋" => wordLens (Cat.plusProgram ws)

private theorem cupPorts_not_cap (ps : List (ℕ × Bool)) (w : ℕ × Bool) : Cat.cupPorts ws ps ≠ .cap w := by
  rcases ps with _ | ⟨p, _ | ⟨p', ps⟩⟩ <;> simp [PlusCatalogue.cupPorts]

private theorem capPorts_cap (ps : List (ℕ × Bool)) (w : ℕ × Bool) :
    Cat.capPorts ws ps = .cap w ↔ ps = [w] := by
  rcases ps with _ | ⟨p, _ | ⟨p', ps⟩⟩ <;> simp [PlusCatalogue.capPorts]

private theorem wlen_single (w : ℕ × Bool) : wlenL (𝐋) [w] = (portWordAt (Cat.plusProgram ws) w).length := by
  rw [coWLenL Cat ws [w]]; simp [spellW, spellItem]

/-- **The coordinates of the readers of a pairing from the first token of a symbolic disc spelling it**: at a pairing
spelled by a symbolic pairing, the number of coordinates and every coordinate are those read off the first token. -/
theorem plusCapV_tok (h : Cat.WordsListed ws) {u v : List (Fin P.R.letters)} (E : Expr P.R.signature u v)
    (q : List Step) {δs : SDisc P} {d : Disc Letter (Section14Composite.Piece P)} {Lw Y Rw : Word}
    {a : Section14Composite.Piece P} (hr : DRel Cat ws δs (.pairing d Lw Y Rw a)) :
    (plusCapV Cat ws hdual E q (.pairing d Lw Y Rw a)).length = coCapLen (𝐋) ((Disc.stoks Cat ws δs).headD dtokNil) ∧
      ∀ i < (plusCapV Cat ws hdual E q (.pairing d Lw Y Rw a)).length,
        (plusCapV Cat ws hdual E q (.pairing d Lw Y Rw a)).getD i 0 =
          coCapAt (𝐋) ((Disc.stoks Cat ws δs).headD dtokNil) (offAt E q) (subArity E (q ++ [Step.compL])) i := by
  rcases δs with ⟨_, _ | _, _⟩ | _ | _ | ⟨ds, L', Y', R', sp⟩ | _
  all_goals try (exact False.elim hr)
  obtain ⟨-, hL, hY, -, hsp⟩ := hr
  have hLw : wlenL (𝐋) L' = Lw.length := by rw [coWLenL, hL]
  have hYl : wlenL (𝐋) Y' = Y.length := by rw [coWLenL, hY]
  have hlw : Expr.arity (leafIdent P.R.signature (Lw.map P.X.letterOf)) = coIdAr (wlenL (𝐋) L') := by
    rw [arity_leafIdent, List.length_map, hLw]
  have htok : (Disc.stoks Cat ws (.pairing ds L' Y' R' sp)).headD dtokNil =
      (4, [ds.port, L', Y', R'], some sp, [], sWLen Cat ws L' + sWLen Cat ws R') := by
    rw [Disc.stoks]; rfl
  rw [htok]
  -- the cap case and the rotation case
  have hcase : (∃ w, a.expr = .cap w ∧ coCapM (𝐋) ((4, [ds.port, L', Y', R'], some sp, [],
        sWLen Cat ws L' + sWLen Cat ws R') : DTok P) = some (portWordAt (Cat.plusProgram ws) w).length) ∨
      ((∀ w, a.expr ≠ .cap w) ∧ coCapM (𝐋) ((4, [ds.port, L', Y', R'], some sp, [],
        sWLen Cat ws L' + sWLen Cat ws R') : DTok P) = none) := by
    obtain ⟨-, hsrc, -, hexp, hom⟩ := hsp
    rcases hse : sp.expr with _ | e
    · have hom := hom hse
      cases hom with
      | bend v =>
          right
          refine ⟨fun w => cupPorts_not_cap Cat ws _ w, ?_⟩
          have : wlenL (𝐋) sp.src = 0 := by rw [coWLenL, hsrc]; rfl
          simp [coCapM, hse, this]
      | rotate v =>
          have hsl : wlenL (𝐋) sp.src = 2 * (spellW Cat ws v).length := by
            rw [coWLenL, hsrc]; simp [WordNode.dualWord]; omega
          by_cases h1 : (spellW Cat ws v).length = 1
          · left
            obtain ⟨l, hl⟩ : ∃ l, spellW Cat ws v = [l] := by
              rcases hv : spellW Cat ws v with _ | ⟨l, _ | ⟨l', r⟩⟩ <;> simp_all
            have hlist : l ∈ Cat.letters := co_listed h v l (by rw [hl]; simp)
            refine ⟨(Cat.leafAddr ws l, false), ?_, ?_⟩
            · show Cat.capPorts ws (Section14Composite.leafPorts Cat ws (spellW Cat ws v)) = _
              rw [hl]; rfl
            · have hw : portWordAt (Cat.plusProgram ws) (Cat.leafAddr ws l, false) = [l] := by
                simp [portWordAt, Cat.word_leafAddr ws l hlist]
              simp [coCapM, hse, hsl, h1, hw]
          · right
            refine ⟨fun w he => h1 ?_, ?_⟩
            · have := (capPorts_cap Cat ws _ w).mp he
              have := congrArg List.length this
              rw [Section14Composite.leafPorts, List.length_map] at this
              simpa using this
            · simp [coCapM, hse, hsl, h1]
    · have ha : a.expr = e := (hexp e hse).symm
      by_cases hc : ∃ w, e = .cap w
      · obtain ⟨w, rfl⟩ := hc
        left
        refine ⟨w, ha, ?_⟩
        have hw1 : (𝐋).getD w.1 0 = (portWordAt (Cat.plusProgram ws) w).length := by
          have := wlen_single Cat ws w; simpa [wlenL] using this
        simp only [coCapM, hse, CExpr.tokens, List.length_singleton, List.headD_cons]
        rw [if_pos (by decide), hw1]
      · right
        refine ⟨fun w he => hc ⟨w, ha ▸ he⟩, ?_⟩
        have : ¬ (e.tokens.length = 1 ∧ (e.tokens.headD ctokNil).1 = 5) := fun h' => hc ((tokens_cap e).mp h')
        simp only [coCapM, hse]
        rw [if_neg this]
  rcases hcase with ⟨w, ha, hm⟩ | ⟨ha, hm⟩
  · have hv : plusCapV Cat ws hdual E q (.pairing d Lw Y Rw a) =
        (readsSlots ((WordNode.dualWord (portWordAt (Cat.plusProgram ws) w) ++
          portWordAt (Cat.plusProgram ws) w).map P.X.letterOf)).map
          (· + (subArity E (q ++ [Step.compL]) + Expr.arity (leafIdent P.R.signature (Lw.map P.X.letterOf)) + 4 +
            offAt E q)) := by
      simp only [plusCapV, ha]
    have hl : (plusCapV Cat ws hdual E q (.pairing d Lw Y Rw a)).length =
        2 * (portWordAt (Cat.plusProgram ws) w).length := by
      rw [hv]; simp [length_readsSlots, WordNode.dualWord]; omega
    refine ⟨by rw [hl]; simp only [coCapLen, hm], fun i hi => ?_⟩
    rw [hl] at hi
    rw [hv, getD_map_add _ _ _ (by simp [length_readsSlots, WordNode.dualWord]; omega),
      readsSlots_getD _ _ (by simp [WordNode.dualWord]; omega)]
    simp only [coCapAt, hm, List.getD_cons_succ, List.getD_cons_zero, hlw] <;> omega
  · have hv : plusCapV Cat ws hdual E q (.pairing d Lw Y Rw a) =
        (rotCoords P.R P.X.letterOf hdual (WordNode.dualWord Y)).map
          (· + (subArity E (q ++ [Step.compL]) + Expr.arity (leafIdent P.R.signature (Lw.map P.X.letterOf)) + 3 +
            offAt E q)) := by
      simp only [plusCapV]
    have hdY : (WordNode.dualWord Y).length = Y.length := by simp [WordNode.dualWord]
    have hl : (plusCapV Cat ws hdual E q (.pairing d Lw Y Rw a)).length = 2 * Y.length := by
      rw [hv, List.length_map, length_rotCoords, hdY]
    refine ⟨by rw [hl]; simp only [coCapLen, hm, List.getD_cons_succ, List.getD_cons_zero, hYl], fun i hi => ?_⟩
    rw [hl] at hi
    rw [hv, getD_map_add _ _ _ (by rw [length_rotCoords, hdY]; omega),
      rotCoords_getD _ _ _ _ _ (by rw [hdY]; omega), hdY]
    simp only [coCapAt, hm, List.getD_cons_succ, List.getD_cons_zero, hlw, hYl] <;> omega

end Tok

end SymPlGH.Paper.Section14Record
