module

public import SymPlGH.Even.Direct.Route.RouteCapReads
public import SymPlGH.Even.Direct.LiftSelRelift
public import SymPlGH.Evaluation.Odd.Record.Row.RowWordCapReads
public import SymPlGH.Evaluation.Odd.Record.LiftedReadRows
public import SymPlGH.Even.Direct.CapsOffRailsC
public import SymPlGH.Even.Direct.Route.RouteLiftPremises
public import SymPlGH.Evaluation.Odd.Record.WalkVisitFrames
public import SymPlGH.Even.Direct.Route.RouteLeafBlockP
public import SymPlGH.Even.Direct.Route.RouteLeafBounds
public import SymPlGH.Evaluation.Odd.Record.WordTabDefs

/-!
# The diagonal slots of the read cups and the read caps of the walk on the relifting algebra

See Theorem 14.1, the diagonal rule (moving a selection through the bend gives the dual selection at the same
slot) and Lemma 14.37 (the turns of a word node are read from its oracle value, the input of a read cap is read at its
oracle value), read in the labelled frame of Lemma 13.25.

The relifting algebra (`liftSelRelift`) has the terms and the denotation of the typed terms, so the input slots of a
read cap of the walk on it, moved by the label `1` and read at its oracle value, are the slots of the oracle value
(`slots_input_cap_relift_one`), diagonal when the oracle value is the selection of the segments of the cap
(`turnDiag_relift_cap`, `turnDiag_relift_cap_one`); so are the slots of a selection read at the oracle value itself
(`slots_input_cap_relift`, `turnDiag_relift_cap_at`).

The output slots of a read cup at a labelling agreeing with a tuple at the slots of its reader layer are the values of
the tuple (`pos_outSelL_readCup_of_agrees`). At the turns of an oracle value these are its slots
(`getElem_selTurns_val`), so the output slots of a read cup of the walk are diagonal when those of its oracle value are
(`turnDiag_outSelL_readCup`).

The walk enters a composite only off the island cores, so it visits caps off the rails when the caps of its root
outside the island cores are (`rowVisits_capsOffRailsC`, `rowVisits_cap_railWord`). A condition of the walk at the
lifts at the caps, on their inputs moved by the labels of the frames, holds at the input of every cap visited from the
root where the flow condition of the walk holds (`visit_cap_input`, from `visit_reached`).

The block of a leaf reads the block of kind F only at the occurrences and the reader blocks, so two blocks of kind F
agreeing there give one block of the leaf (`leafBlk_congr_F`, `routeLeafBlk_congr_F`); a subterm keeps the bound of the
selections of its root (`selBound_of_subAt`).

The index of a key of the word tables is the word key of its block and class after the base of its node, orientation,
lift and member (`wordKeyAt_tabBase`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The read caps on the relifting algebra -/

section Relift

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a) (un : Fin RT.letters → Fin R₀.letters)
  (hun : ∀ x, RT.readerCount x = readers (un x)) (act : H → RT.Perms → RT.Perms) (P' : DecoProgram)
  (D' : DecoReading RT) (hunlo : ∀ l a, un (T.lo l a) = a) (hS : T.ActsOnSorts readers hreaders act)
  (hcons : ∀ (a : ℕ) (m : RT.Perms) (b : Bool), SelWord.letters (DecoSel.den P' D' (.ref a m b)) =
    T.word ((SelWord.letters (DecoSel.den P' D' (.ref a m b))).map un) (refLift T un P' D' a b))
  (lo : Letter → Fin R₀.letters) (P : DecoProgram)
  (hrtD : ∀ (l : H) (σ : DecoSel RT RT.Perms), EvenProg.NoDupRef σ →
    untypeSel readers un hun (DecoSel.den P' D' (retypeRef T readers hreaders un hun act P' D' lo P l σ)) =
      untypeSel readers un hun (DecoSel.den P' D' σ))

local notation "AR" => liftSelRelift T readers hreaders un hun act P' D' hunlo hS hcons lo P hrtD

variable (TL : LiftedLetters RT R₀.letters H) (lo₀ : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (ws : WordProgram) (trLabel : ℕ) (isStrip : ℕ → Bool) (Or Ir : ℕ → DecoSel RT RT.Perms)

/-- **A selection of the walk on the relifting algebra read at the oracle value of a read cap has its slot values**
(Lemmas 14.34 and 14.37): the input condition of the walk at the label `1`. -/
theorem slots_input_cap_relift {q : ℕ × Bool} {off : ℕ} (σ : (AR).Sel)
    (hin : InputCT P' D' trLabel Or Ir (CExpr.cap (S := R₀.signature) q) off 1 σ.1) :
    ((AR).den σ).map (fun x => x.2.val) = slotVals (DecoSel.den P' D' (Or off)) := by
  have hin' : DecoSel.den P' D' σ.1 = SelWord.move 1⁻¹ (DecoSel.den P' D' (Or off)) := hin
  rw [inv_one, SelWord.move_one] at hin'
  show (untypeSel readers un hun (DecoSel.den P' D' σ.1)).map _ = _
  rw [map_val_untypeSel, hin']

/-- **The slots of a selection of the walk on the relifting algebra read at the oracle value of a read cap are
diagonal** (the diagonal rule; `turnDiag_input_cap`). -/
theorem turnDiag_relift_cap_at [RT.PrincipalReaders] (hD : DualStarts D') {q : ℕ × Bool} {ρ : H} {off : ℕ}
    (σ : (AR).Sel)
    (hin : InputCT P' D' trLabel Or Ir (CExpr.cap (S := R₀.signature) q) off 1 σ.1)
    (hshape : OracleShapeT TL lo₀ tl ws P' trLabel isStrip Ir (CExpr.cap (S := R₀.signature) q) ρ off (Or off)) :
    TurnDiag (portWordAt ws q).length (TSel.pos ((AR).den σ)) := by
  show TurnDiag _ (TSel.pos (untypeSel readers un hun (DecoSel.den P' D' σ.1)))
  rw [pos_untypeSel]
  exact turnDiag_input_cap TL lo₀ tl ws P' trLabel isStrip Or Ir hD hin hshape

end Relift

/-! ## The output slots of the read cups -/

section Cups

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **A function agreeing with a diagonal one on both halves is diagonal.** -/
theorem turnDiag_of_eqOn {n : ℕ} {p p' : ℕ → ℕ} (hp : TurnDiag n p) (h : ∀ k < n + n, p' k = p k) :
    TurnDiag n p' := by
  intro k hk
  rw [h k (by omega), h (n + n - 1 - k) (by omega)]
  exact hp k hk

/-- **The turns of a selected word have its slots.** -/
theorem getElem_selTurns_val {d : ℕ} (hr : ∀ a, R.readerCount a ≤ d) (s : SelWord R) {k : ℕ} (hk : k < s.length) :
    ((selTurns hr s)[k]?).map Fin.val = some (R.posOf s k) := by
  unfold selTurns RecordDatum.posOf
  rw [List.getElem?_map, List.getElem?_eq_getElem hk]
  rfl

variable {RT : RecordDatum L} {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] (T : LiftedLetters RT n H)
  (readers : Fin n → ℕ) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a)
  (couponOutL : H → Fin S.coupons → RT.Perms → TSel readers → TSel readers)
  (couponLetters : ∀ ρ k g (tu : TSel readers), tu.letters = S.input k → (couponOutL ρ k g tu).letters = S.output k)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (hrL : ∀ a, readers a ≤ d)
  (lo : Letter → Fin n) (letterCup : ∀ a : Letter, OExpr S [] [lo a, lo (dualLetter a)])

include couponLetters in
/-- **The output slots of a read cup agreeing with a tuple at the slots of its reader layer are the values of the
tuple** (Lemma 14.37: the turns of a read cup are its output slots). -/
theorem pos_outSelL_readCup_of_agrees (u : Word) (ρ : H) (ℓ : Expr.Labels RT.Perms readers (readCup lo letterCup u))
    (τ : List (Fin d))
    (hag : Agrees code hrL (readCup lo letterCup u) ℓ ((readsSlots ((u ++ WordNode.dualWord u).map lo)).map
      (· + (1 + Expr.arity (wordCup lo letterCup u)))) τ)
    {k : ℕ} (hk : k < ((u ++ WordNode.dualWord u).map lo).length) :
    (τ[k]?).map Fin.val =
      some (TSel.pos (T.outSelL readers hreaders couponOutL ρ (readCup lo letterCup u) ℓ []) k) := by
  have hy : List.Forall₂ (fun p t => (code ℓ.1 :: (Expr.encode code hrL (wordCup lo letterCup u) ℓ.2.1 ++
      Expr.encode code hrL (readsOn (S := S) ((u ++ WordNode.dualWord u).map lo)) ℓ.2.2))[p]? = some t)
      (([] : List ℕ).map (· + 1) ++ (readsSlots ((u ++ WordNode.dualWord u).map lo)).map
        (· + (1 + Expr.arity (wordCup lo letterCup u)))) τ := by
    unfold Agrees at hag
    rw [List.map_nil, List.nil_append]
    exact hag
  have h2 := (agrees_arms code hrL (fun p hp => absurd hp List.not_mem_nil) hy).2
  have h2' : Agrees code hrL (readsOn (S := S) ((u ++ WordNode.dualWord u).map lo)) ℓ.2.2
      (readsSlots ((u ++ WordNode.dualWord u).map lo)) τ := by
    simpa using h2
  have hmid : (T.outSelL readers hreaders couponOutL ρ (wordCup lo letterCup u) ℓ.2.1 []).letters =
      (u ++ WordNode.dualWord u).map lo :=
    T.letters_outSelL couponLetters ρ _ ℓ.2.1 _ rfl
  have hpos : (T.outSelL readers hreaders couponOutL ρ (readCup lo letterCup u) ℓ []).pos =
      LiftedLetters.readsPosL readers _ ℓ.2.2 :=
    T.pos_outSelL_readsOn readers hreaders couponOutL ρ _ ℓ.2.2 _ hmid
  rw [hpos]
  exact readsPosL_of_agrees code hrL _ ℓ.2.2 τ h2' k hk

include couponLetters in
/-- **The output slots of a read cup agreeing with the turns of a selected word are diagonal when the slots of the
word are** (the diagonal rule; Lemma 14.37): the output slots are the slots of the word on both halves. -/
theorem turnDiag_outSelL_readCup (hr : ∀ a, RT.readerCount a ≤ d) (u : Word) (ρ : H)
    (ℓ : Expr.Labels RT.Perms readers (readCup lo letterCup u)) (s : SelWord RT)
    (hag : Agrees code hrL (readCup lo letterCup u) ℓ ((readsSlots ((u ++ WordNode.dualWord u).map lo)).map
      (· + (1 + Expr.arity (wordCup lo letterCup u)))) (selTurns hr s))
    (hdiag : TurnDiag u.length (RT.posOf s)) :
    TurnDiag u.length (TSel.pos (T.outSelL readers hreaders couponOutL ρ (readCup lo letterCup u) ℓ [])) := by
  have hlen : s.length = u.length + u.length := by
    have h := List.Forall₂.length_eq hag
    simp only [List.length_map, length_readsSlots, List.length_append, length_dualWord, length_selTurns] at h
    exact h.symm
  refine turnDiag_of_eqOn hdiag fun k hk => ?_
  have hk' : k < ((u ++ WordNode.dualWord u).map lo).length := by
    simp only [List.length_map, List.length_append, length_dualWord]
    exact hk
  have h1 := pos_outSelL_readCup_of_agrees T readers hreaders couponOutL couponLetters code hrL lo letterCup u ρ ℓ
    (selTurns hr s) hag hk'
  rw [getElem_selTurns_val hr s (by omega)] at h1
  exact (Option.some.inj h1).symm

end Cups

/-! ## The caps visited by the walk -/

section Visits

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n} {H : Type} [Group H]
  {readers : Fin n → ℕ} {d : ℕ} {code : R.Perms ↪ Fin d} {act : H → R.Perms → R.Perms} {inProgram outP : CExpr S → H}
  {ws : WordProgram}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  {Z : Type} {AL : Z → LiftSelAlg n readers R.Perms H mv}
  {HoutL : (z : Z) → CExpr S → List (Fin d) → ℕ → H → (AL z).Sel → (AL z).Sel}
  {carries : Fin S.coupons → Bool} {isIslandC : CExpr S → Bool} {rail : Letter → Bool}

/-- **The nodes visited by the walk have their caps outside the island cores off the rails** when the root has
(Lemmas 14.36 and 14.37): the walk enters a composite only off the island cores. -/
theorem rowVisits_capsOffRailsC {v₀ v : RowVisit S H Z (fun z => (AL z).Sel) d}
    (hv : RowVisits code act inProgram outP ws AL HoutL carries isIslandC v₀ v)
    (h₀ : CExpr.CapsOffRailsC isIslandC ws rail v₀.node) : CExpr.CapsOffRailsC isIslandC ws rail v.node := by
  induction hv with
  | root => exact h₀
  | @compL v f g _ hn hi ih =>
      have h := ih
      rw [hn] at h
      have hi' : isIslandC (.comp f g) = false := (Bool.or_eq_false_iff.mp hi).1
      rcases h with h | h
      · rw [hi'] at h
        cases h
      · exact h.1
  | @compR v f g _ hn hi ih =>
      have h := ih
      rw [hn] at h
      have hi' : isIslandC (.comp f g) = false := (Bool.or_eq_false_iff.mp hi).1
      rcases h with h | h
      · rw [hi'] at h
        cases h
      · exact h.2
  | @tensorL v f g _ hn ih =>
      have h := ih
      rw [hn] at h
      exact h.1
  | @tensorR v f g _ hn ih =>
      have h := ih
      rw [hn] at h
      exact h.2

/-- **A cap visited by the walk closes a word off the rails** when the caps of the root outside the island cores do
(Lemmas 14.36 and 14.37: the rails are never selected at a block). -/
theorem rowVisits_cap_railWord {v₀ v : RowVisit S H Z (fun z => (AL z).Sel) d}
    (hv : RowVisits code act inProgram outP ws AL HoutL carries isIslandC v₀ v)
    (h₀ : CExpr.CapsOffRailsC isIslandC ws rail v₀.node) {w : ℕ × Bool} (hn : v.node = .cap w) :
    railWord rail (portWordAt ws w) = false := by
  have h := rowVisits_capsOffRailsC hv h₀
  rw [hn] at h
  exact railWord_eq_false_of_forall h

end Visits

/-! ## The conditions of the walk at the lifts at the visited caps -/

section Frames

open SymPlGH.Evaluation.Odd.Record.EvenProg

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {readers : Fin n → ℕ}
  {d : ℕ} {code : R.Perms ↪ Fin d} {act : H → R.Perms → R.Perms} {inProgram outP : CExpr S → H} {ws : WordProgram}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  {Z : Type} {AL : Z → LiftSelAlg n readers R.Perms H mv}
  {HoutL : (z : Z) → CExpr S → List (Fin d) → ℕ → H → (AL z).Sel → (AL z).Sel}
  {carries : Fin S.coupons → Bool} {isIslandC : CExpr S → Bool}
  {v₀ : RowVisit S H Z (fun z => (AL z).Sel) d} {z : Z} {Inv : (AL z).Sel → Prop} {y : List (Fin d)}
  {St : Type} {enc : (AL z).Sel → St}
  {T : EvenTables M hsize Λ val}
  {HL : CExpr S → List (Fin d) → ℕ → H → R.Perms → H → (AL z).Sel → Fin M.blocks → T.Entry}
  {C : CExpr S → List (Fin d) → ℕ → H → R.Perms → H → (AL z).Sel → Prop}
  {C' : CExpr S → List (Fin d) → ℕ → H → (AL z).Sel → Prop} {lift : Fin n → H}
  {tag : ℕ → ℕ} {start nV iL : ℕ → ℕ} {inPT outPT : ℕ → H} {topT : ℕ → H → R.Perms} {island occR : ℕ → Bool}
  {leafR leafO : ℕ → ℕ → ℕ → LiftSt H R.Perms → St → (Fin M.blocks → T.Entry) × St × ℕ}
  {islandCol : ℕ → ℕ → ℕ → LiftSt H R.Perms → St → St → Fin M.blocks → T.Entry}
  {tk dr : St → ℕ → St} {mvS : R.Perms → H → St → St} {ct : St → St → St}

end Frames

/-! ## The blocks of kind F at the leaves -/

section KindF

open SymPlGH.Evaluation.Odd.Record.EvenProg (SubAt)
open SymPlGH.Evaluation.Summation (FoldDefs)

variable {n : ℕ} {S : CouponSignature n} {H : Type} {Context : Type} {r : ℕ}

/-- **Two blocks of kind F agreeing at the occurrences and the reader blocks give one block of a leaf** (Lemma 14.36):
the block of a leaf reads the block of kind F only there. -/
theorem leafBlk_congr_F {island : CExpr S → Bool} {carries : Fin S.coupons → Bool}
    {bF bF' bI bU bA bT bC : Context → CExpr S → ℕ → ℕ → H → H → FoldDefs r} (x : Context) (c : CExpr S) (t off : ℕ)
    (ρ σ : H) (hc : IsEvalLeaf carries island c)
    (h : ((∃ k, c = .occ k) ∨ IsReaderBlock carries island c) → bF x c t off ρ σ = bF' x c t off ρ σ) :
    leafBlk island bF bI bU bA bT bC x c t off ρ σ = leafBlk island bF' bI bU bA bT bC x c t off ρ σ := by
  cases c with
  | comp f g =>
      dsimp only [leafBlk]
      split
      · rfl
      · rename_i hi
        refine h (Or.inr ⟨by simpa using hi, ?_⟩)
        have h' : (island (.comp f g) || occReadNode carries f g) = true := hc
        simpa [hi] using h'
  | occ k => exact h (Or.inl ⟨k, rfl⟩)
  | read _ => exact h (Or.inr trivial)
  | select _ => exact h (Or.inr trivial)
  | tensor _ _ => exact hc.elim
  | identity _ => rfl
  | cup _ => rfl
  | cap _ => rfl
  | table _ _ _ => rfl

/-- **Two blocks of kind F agreeing at the occurrences and the reader blocks give one block of a leaf at the route.** -/
theorem routeLeafBlk_congr_F (nb nC dS nP : ℕ) {island : CExpr S → Bool} {carries : Fin S.coupons → Bool}
    {bF bF' bC : Context → CExpr S → ℕ → ℕ → H → H → FoldDefs r} (bA bO bW baseIn baseOut : Context → ℕ → ℕ)
    (x : Context) (c : CExpr S) (t off : ℕ) (ρ σ : H) (hc : IsEvalLeaf carries island c)
    (h : ((∃ k, c = .occ k) ∨ IsReaderBlock carries island c) → bF x c t off ρ σ = bF' x c t off ρ σ) :
    routeLeafBlk nb nC dS nP island bF bC bA bO bW baseIn baseOut x c t off ρ σ =
      routeLeafBlk nb nC dS nP island bF' bC bA bO bW baseIn baseOut x c t off ρ σ := by
  unfold routeLeafBlk wordLeafBlk
  exact leafBlk_congr_F x c t off ρ σ hc h

/-- **A subterm keeps the bound of the selections of its root.** -/
theorem selBound_of_subAt {B : ℕ} {c : CExpr S} {q v : ℕ} (hc : SelBound B c) {s : CExpr S} {q' v' : ℕ}
    (h : SubAt c q v s q' v') : SelBound B s := by
  induction h with
  | refl => exact hc
  | compL _ ih => exact ih.1
  | compR _ ih => exact ih.2
  | tens_l _ ih => exact ih.1
  | tens_r _ ih => exact ih.2

end KindF

/-! ## The keys of the word tables as word keys -/

section Keys

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {M : MoritaLines R laws} (VC : WordClasses T M) {G : Type} {nH nG : ℕ}
  (eH : H ≃ Fin nH) (eG : G ≃ Fin nG) (L0 : ℕ)

end Keys

end SymPlGH.Record.Direct
