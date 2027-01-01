module

public import SymPlGH.Evaluation.Odd.Record.LiftedSlotsFix
public import SymPlGH.Even.Direct.Route.RouteMirrorTable
public import SymPlGH.Even.Direct.RailCap
public import SymPlGH.Evaluation.Odd.Record.Even.EvenReadTurnDiag
public import SymPlGH.Even.Direct.CExprMapSig

/-!
# The labels of the word nodes of the expansion over the datum with mirrors

Lemmas 14.36 and 14.37, read in the labelled frame of
Section 13, over the datum with mirrors Lemma 17.24.

The walk of an island core reads its nodes over the expansion with unread rail caps of the datum with mirrors, whose
table is the table of the datum read there (`mirrorTable`). Its read cups and caps are those of the datum read in the
datum with mirrors: a map of coupon types keeping the words carries the read cup and the cap of a word to the read cup
and the cap of the word over the images of the cups and caps of the letters (`mapSig_readCup`, `mapSig_wordCapAt`), and
the cup and cap coupons of a letter of the datum are the cup and cap coupons of the letter in the datum with mirrors
(`toMirrors_letterCupOf`, `toMirrors_letterCapOf`). So every word node of the expansion over the datum with mirrors
expands to the expansion of the same word node over the datum read in the datum with mirrors, and has its labels fixed
by its reader slots at the lifts where that expansion has (`slotsFixL_mirrorWordNodes`). The coordinates of the turn
slots of a word node are the reader slots of its expansion (`turnCoords_wordNode`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Record.Direct (Letter Word OExpr dualLetter castTarget castSource readsOn wordCup wordCap readCup readCap
  wordCapAt)

/-! ## Read cups and caps along a map of coupon types -/

section MapSig

variable {n : ℕ} {S S' : CouponSignature n} (f : Fin S.coupons → Fin S'.coupons)
  (hin : ∀ k, S'.input (f k) = S.input k) (hout : ∀ k, S'.output (f k) = S.output k)

private theorem mapSig_castTarget_aux {u v v' : List (Fin n)} (h : v = v') (e : Expr S u v) :
    Expr.mapSig f hin hout (castTarget h e) = castTarget h (Expr.mapSig f hin hout e) := by
  subst h
  rfl

private alias mapSig_castSource_aux := SymPlGH.Record.Direct.mapSig_castSource

private theorem mapSig_castTarget_heq_aux {u v v' : List (Fin n)} (h : v = v') (e : Expr S u v) :
    HEq (Expr.mapSig f hin hout (castTarget h e)) (Expr.mapSig f hin hout e) := by
  subst h
  rfl

private theorem mapSig_castSource_heq_aux {u u' v : List (Fin n)} (h : u = u') (e : Expr S u v) :
    HEq (Expr.mapSig f hin hout (castSource h e)) (Expr.mapSig f hin hout e) := by
  subst h
  rfl

private theorem mapSig_readsOn_aux : ∀ w : List (Fin n),
    Expr.mapSig f hin hout (readsOn (S := S) w) = readsOn (S := S') w
  | [] => rfl
  | a :: w => by
      show Expr.mapSig f hin hout (castSource _ (Expr.tensor (Expr.read a) (readsOn w))) =
        castSource _ (Expr.tensor (Expr.read a) (readsOn w))
      rw [mapSig_castSource_aux]
      show castSource _ (Expr.tensor (Expr.read a) (Expr.mapSig f hin hout (readsOn w))) = _
      rw [mapSig_readsOn_aux w]

variable (lo : Letter → Fin n)

/-- **The genuine cup of a word along a map of coupon types** is the genuine cup over the images of the cups of the
letters. -/
theorem mapSig_wordCup (letterCup : ∀ a : Letter, OExpr S [] [lo a, lo (dualLetter a)]) : ∀ w : Word,
    Expr.mapSig f hin hout (wordCup lo letterCup w) = wordCup lo (fun a => Expr.mapSig f hin hout (letterCup a)) w
  | [] => rfl
  | a :: w => by
      show Expr.mapSig f hin hout (castTarget _ _) = castTarget _ _
      rw [mapSig_castTarget_aux]
      simp only [Expr.mapSig, mapSig_wordCup letterCup w]

/-- **The genuine cap of a word along a map of coupon types** is the genuine cap over the images of the caps of the
letters. -/
theorem mapSig_wordCap (letterCap : ∀ a : Letter, OExpr S [lo (dualLetter a), lo a] []) : ∀ w : Word,
    Expr.mapSig f hin hout (wordCap lo letterCap w) = wordCap lo (fun a => Expr.mapSig f hin hout (letterCap a)) w
  | [] => rfl
  | a :: w => by
      show Expr.mapSig f hin hout (castSource _ _) = castSource _ _
      rw [mapSig_castSource_aux]
      show castSource _ (Expr.comp _ (Expr.mapSig f hin hout (castSource _ (wordCap lo letterCap w)))) = _
      rw [mapSig_castSource_aux, mapSig_wordCap letterCap w]
      rfl

/-- **The read cup of a word along a map of coupon types** is the read cup over the images of the cups of the
letters. -/
theorem mapSig_readCup (letterCup : ∀ a : Letter, OExpr S [] [lo a, lo (dualLetter a)]) (w : Word) :
    Expr.mapSig f hin hout (readCup lo letterCup w) = readCup lo (fun a => Expr.mapSig f hin hout (letterCup a)) w := by
  show Expr.comp (Expr.mapSig f hin hout (wordCup lo letterCup w)) (Expr.mapSig f hin hout (readsOn _)) = _
  rw [mapSig_wordCup, mapSig_readsOn_aux]
  rfl

/-- **The read cap of a word along a map of coupon types** is the read cap over the images of the caps of the
letters. -/
theorem mapSig_readCap (letterCap : ∀ a : Letter, OExpr S [lo (dualLetter a), lo a] []) (w : Word) :
    Expr.mapSig f hin hout (readCap lo letterCap w) = readCap lo (fun a => Expr.mapSig f hin hout (letterCap a)) w := by
  show Expr.comp (Expr.mapSig f hin hout (readsOn _)) (Expr.mapSig f hin hout (wordCap lo letterCap w)) = _
  rw [mapSig_wordCap, mapSig_readsOn_aux]
  rfl

/-- **The cap of the expansion at a word along a map of coupon types** is the cap over the images of the caps of the
letters. -/
theorem mapSig_wordCapAt (letterCap : ∀ a : Letter, OExpr S [lo (dualLetter a), lo a] []) (rail : Letter → Bool)
    (w : Word) :
    Expr.mapSig f hin hout (wordCapAt lo letterCap rail w) =
      wordCapAt lo (fun a => Expr.mapSig f hin hout (letterCap a)) rail w := by
  unfold wordCapAt
  split_ifs
  · exact mapSig_wordCap f hin hout lo letterCap w
  · exact mapSig_readCap f hin hout lo letterCap w

end MapSig

section Casts

private theorem heq_coupon_aux {n : ℕ} {S : CouponSignature n} {k k' : Fin S.coupons} (h : k = k') :
    HEq (Expr.coupon k : Expr S _ _) (Expr.coupon k' : Expr S _ _) := by
  subst h
  rfl

private theorem castTarget_heq_aux {n : ℕ} {S : CouponSignature n} {u v v' : List (Fin n)} (h : v = v')
    (e : Expr S u v) : HEq (castTarget h e) e := by
  subst h
  rfl

private theorem castSource_heq_aux {n : ℕ} {S : CouponSignature n} {u u' v : List (Fin n)} (h : u = u')
    (e : Expr S u v) : HEq (castSource h e) e := by
  subst h
  rfl

private theorem mapSig_coupon_heq_aux {n : ℕ} {S S' : CouponSignature n} (f : Fin S.coupons → Fin S'.coupons)
    (hin : ∀ k, S'.input (f k) = S.input k) (hout : ∀ k, S'.output (f k) = S.output k) (k : Fin S.coupons) :
    HEq (Expr.mapSig f hin hout (Expr.coupon k)) (Expr.coupon (f k) : Expr S' _ _) := by
  have key : ∀ {a b : List (Fin n)} (e' : Expr S' a b) (ha : a = S.input k) (hb : b = S.output k),
      HEq (hb ▸ ha ▸ e' : Expr S' (S.input k) (S.output k)) e' := by
    intro a b e' ha hb
    subst ha hb
    rfl
  exact key (Expr.coupon (f k)) (hin k) (hout k)

end Casts

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)


/-! ## The cups and caps of the letters in the datum with mirrors -/

section Letters

variable {L : ExactFieldPresentation} {R : RecordDatum L} (lo : Letter → Fin R.letters)
  (hdual : ∀ a, lo (dualLetter a) = R.dual (lo a)) (hd : ∀ a, lo (dualLetter a) = R.withMirrors.dual (lo a))

/-- The cup coupon of a letter of the datum is the cup coupon of the letter in the datum with mirrors. -/
theorem embedIdx_datumCup (b : Fin R.letters) : R.embedIdx (datumCup R b) = datumCup R.withMirrors b := by
  apply Fin.ext
  have h : ¬ (datumCup R b).val < R.coupons := by
    show ¬ R.coupons + b.val < R.coupons
    omega
  rw [R.embedIdx_val_ge h]
  simp only [datumCup, RecordDatum.withMirrors_coupons', RecordDatum.withMirrors_letters]
  omega

/-- The cap coupon of a letter of the datum is the cap coupon of the letter in the datum with mirrors. -/
theorem embedIdx_datumCap (b : Fin R.letters) : R.embedIdx (datumCap R b) = datumCap R.withMirrors b := by
  apply Fin.ext
  have h : ¬ (datumCap R b).val < R.coupons := by
    show ¬ R.coupons + R.letters + b.val < R.coupons
    omega
  rw [R.embedIdx_val_ge h]
  simp only [datumCap, RecordDatum.withMirrors_coupons', RecordDatum.withMirrors_letters]
  omega

/-- **The genuine cup of a letter read in the datum with mirrors** is its genuine cup there. -/
theorem toMirrors_letterCupOf (a : Letter) :
    R.toMirrors (letterCupOf lo hdual a) = letterCupOf (R := R.withMirrors) lo hd a := by
  refine eq_of_heq ?_
  unfold RecordDatum.toMirrors letterCupOf
  refine (mapSig_castTarget_heq_aux _ _ _ _ _).trans ((mapSig_castSource_heq_aux _ _ _ _ _).trans ?_)
  refine (mapSig_coupon_heq_aux _ _ _ _).trans ?_
  refine (heq_coupon_aux (embedIdx_datumCup (lo a))).trans ?_
  exact ((castTarget_heq_aux _ _).trans (castSource_heq_aux _ _)).symm

/-- **The genuine cap of a letter read in the datum with mirrors** is its genuine cap there. -/
theorem toMirrors_letterCapOf (a : Letter) :
    R.toMirrors (letterCapOf lo hdual a) = letterCapOf (R := R.withMirrors) lo hd a := by
  refine eq_of_heq ?_
  unfold RecordDatum.toMirrors letterCapOf
  refine (mapSig_castTarget_heq_aux _ _ _ _ _).trans ((mapSig_castSource_heq_aux _ _ _ _ _).trans ?_)
  refine (mapSig_coupon_heq_aux _ _ _ _).trans ?_
  refine (heq_coupon_aux (embedIdx_datumCap (lo a))).trans ?_
  exact ((castTarget_heq_aux _ _).trans (castSource_heq_aux _ _)).symm

/-- **The read cup of a word over the datum with mirrors** is its read cup over the datum read there. -/
theorem toMirrors_readCup (w : Word) :
    R.toMirrors (readCup lo (letterCupOf lo hdual) w) = readCup lo (letterCupOf (R := R.withMirrors) lo hd) w := by
  have h₂ : (fun a => R.toMirrors (letterCupOf lo hdual a)) = letterCupOf (R := R.withMirrors) lo hd :=
    funext (toMirrors_letterCupOf lo hdual hd)
  exact (mapSig_readCup R.embedIdx R.input_embedIdx R.output_embedIdx lo (letterCupOf lo hdual) w).trans
    (congrArg (fun lc => readCup lo lc w) h₂)

/-- **The cap of the expansion at a word over the datum with mirrors** is its cap over the datum read there. -/
theorem toMirrors_wordCapAt (rail : Letter → Bool) (w : Word) :
    R.toMirrors (wordCapAt lo (letterCapOf lo hdual) rail w) =
      wordCapAt lo (letterCapOf (R := R.withMirrors) lo hd) rail w := by
  have h₂ : (fun a => R.toMirrors (letterCapOf lo hdual a)) = letterCapOf (R := R.withMirrors) lo hd :=
    funext (toMirrors_letterCapOf lo hdual hd)
  exact (mapSig_wordCapAt R.embedIdx R.input_embedIdx R.output_embedIdx lo (letterCapOf lo hdual) rail w).trans
    (congrArg (fun lc => wordCapAt lo lc rail w) h₂)

end Letters

/-! ## The word nodes of the expansion over the datum with mirrors -/

section WordNodes

variable {L : ExactFieldPresentation} {R : RecordDatum L} (lo : Letter → Fin R.letters)
  (hdual : ∀ a, lo (dualLetter a) = R.dual (lo a)) (hd : ∀ a, lo (dualLetter a) = R.withMirrors.dual (lo a))
  (rail : Letter → Bool) (table : ℕ → (u v : Word) → Option (OExpr R.signature (u.map lo) (v.map lo)))
  (ws : WordProgram)
  {RT : RecordDatum L} {H : Type} [Group H] (T : LiftedLetters RT R.letters H) (laws : RT.Laws)
  (mat : ∀ k, Matrix (WordIdx T.dim (R.signature.output k)) (WordIdx T.dim (R.signature.input k)) L.K)
  (mat' : ∀ k, Matrix (WordIdx T.dim (R.withMirrors.signature.output k))
    (WordIdx T.dim (R.withMirrors.signature.input k)) L.K)
  (A : H → Matrix RT.Reg RT.Reg L.K) (act : H → RT.Perms → RT.Perms) {d : ℕ} (code : RT.Perms ↪ Fin d)
  (hr : ∀ a, R.readerCount a ≤ d)

/-- **The word nodes of the expansion over the datum with mirrors have their labels fixed by their reader slots** at
the lifts where those of the expansion over the datum have Lemma 17.24: the expansion of a word node over the datum with
mirrors is the expansion over the datum read there (`mirrorTable`, `toMirrors_readCup`, `toMirrors_wordCapAt`), and the
labels fixed by the reader slots pass along the embedding of the coupons (`slotsFixL_mapSig`), whose matrices are kept
(`hmat`). -/
theorem slotsFixL_mirrorWordNodes (hmat : ∀ k, HEq (mat' (R.embedIdx k)) (mat k))
    (hbase : ∀ c : CExpr R.signature, IsWordNode c → ∀ {E : Σ u v, OExpr R.signature u v} {ps : List ℕ},
      CExpr.expandVars (datumExpansionAt lo hdual rail table) ws c = some (E, ps) →
        T.SlotsFixL laws mat A act R.readerCount code hr E.2.2) :
    ∀ c : CExpr R.withMirrors.signature, IsWordNode c → ∀ {E : Σ u v, OExpr R.withMirrors.signature u v}
      {ps : List ℕ}, CExpr.expandVars (datumExpansionAt (R := R.withMirrors) lo hd rail (mirrorTable lo table)) ws c =
        some (E, ps) → T.SlotsFixL laws mat' A act R.readerCount code hr E.2.2
  | .table l s t, _, E, ps, hE => by
      simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at hE
      obtain ⟨e', he', rfl, rfl⟩ := hE
      obtain ⟨e, he, rfl⟩ := (mirrorTable_eq_some lo table l _ _ e').mp he'
      have hb := hbase (.table l s t) trivial (E := ⟨_, _, e⟩) (ps := [])
        (by show Option.map _ (table l (portWordAt ws s) (portWordAt ws t)) = _; rw [he]; rfl)
      exact T.slotsFixL_mapSig laws mat A act R.readerCount code hr R.embedIdx R.input_embedIdx R.output_embedIdx
        mat' hmat e hb
  | .identity w, _, E, ps, hE => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hE
      obtain ⟨rfl, rfl⟩ := hE
      intro ρ ℓ ℓ' τ hc hc' _ _
      exact (show ℓ = (1 : RT.Perms) from hc).trans (show ℓ' = (1 : RT.Perms) from hc').symm
  | .cup q, _, E, ps, hE => by
      simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at hE
      obtain ⟨e', he', rfl, rfl⟩ := hE
      have he'' : e' = R.toMirrors (readCup lo (letterCupOf lo hdual) (portWordAt ws q)) :=
        (Option.some.inj he').symm.trans (toMirrors_readCup lo hdual hd _).symm
      subst he''
      have hb := hbase (.cup q) trivial (E := ⟨_, _, readCup lo (letterCupOf lo hdual) (portWordAt ws q)⟩) (ps := [])
        rfl
      exact T.slotsFixL_mapSig laws mat A act R.readerCount code hr R.embedIdx R.input_embedIdx R.output_embedIdx
        mat' hmat _ hb
  | .cap q, _, E, ps, hE => by
      simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at hE
      obtain ⟨e', he', rfl, rfl⟩ := hE
      have he'' : e' = R.toMirrors (wordCapAt lo (letterCapOf lo hdual) rail (portWordAt ws q)) :=
        (Option.some.inj he').symm.trans (toMirrors_wordCapAt lo hdual hd rail _).symm
      subst he''
      have hb := hbase (.cap q) trivial
        (E := ⟨_, _, wordCapAt lo (letterCapOf lo hdual) rail (portWordAt ws q)⟩) (ps := []) rfl
      exact T.slotsFixL_mapSig laws mat A act R.readerCount code hr R.embedIdx R.input_embedIdx R.output_embedIdx
        mat' hmat _ hb
  | .occ _, h, _, _, _ => h.elim
  | .read _, h, _, _, _ => h.elim
  | .select _, h, _, _, _ => h.elim
  | .comp _ _, h, _, _, _ => h.elim
  | .tensor _ _, h, _, _, _ => h.elim

end WordNodes

/-! ## The turn coordinates of the word nodes -/

section Turns

variable {L : ExactFieldPresentation} {R : RecordDatum L} (X : CompressedExpansion R.signature)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)]) (ws : WordProgram)

/-- **The coordinates of the turn slots of a word node are the reader slots of its expansion**, when the cups of the
expansion are the read cups of the words and the reader slots of a read cup are its reader layer (`hcupT`). -/
theorem turnCoords_wordNode (hcupX : ∀ w, X.cup w = some (readCup X.letterOf letterCup w))
    (hcupT : ∀ w, readSlots (readCup X.letterOf letterCup w) =
      (readsSlots ((w ++ WordNode.dualWord w).map X.letterOf)).map
        (· + (1 + Expr.arity (wordCup X.letterOf letterCup w)))) :
    ∀ c : CExpr R.signature, IsWordNode c → ∀ {E : Σ u v, OExpr R.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → turnCoords X letterCup ws c = readSlots E.2.2
  | .table l s t, _, E, ps, hE => by
      simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at hE
      obtain ⟨e, he, rfl, rfl⟩ := hE
      simp only [turnCoords, he]
  | .identity w, _, E, ps, hE => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hE
      obtain ⟨rfl, rfl⟩ := hE
      rfl
  | .cup q, _, E, ps, hE => by
      simp only [CExpr.expandVars, hcupX, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hE
      obtain ⟨rfl, rfl⟩ := hE
      exact (hcupT _).symm
  | .cap q, _, E, ps, hE => by
      simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at hE
      obtain ⟨e, he, rfl, rfl⟩ := hE
      simp only [turnCoords, he]
  | .occ _, h, _, _, _ => h.elim
  | .read _, h, _, _, _ => h.elim
  | .select _, h, _, _, _ => h.elim
  | .comp _ _, h, _, _, _ => h.elim
  | .tensor _ _, h, _, _, _ => h.elim

end Turns

section MirrorTurns

variable {L : ExactFieldPresentation} {R : RecordDatum L} (ws : WordProgram)

end MirrorTurns

end SymPlGH.Record.Direct
