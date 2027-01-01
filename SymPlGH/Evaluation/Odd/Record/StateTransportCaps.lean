module

public import SymPlGH.Evaluation.Odd.Record.TransportConst

/-!
# The caps of a transport at the typed letters of its states

Lemmas 14.37, 14.32 and 13.25 (the typed letters of
the states).

A transport reads every letter it passes relative to the current on its right (`lo M y`). Suppose every such letter is
a letter of a datum, the typed letter `ty M y` of `y` before the current `M` (`lo M y = lo' (ty M y)`), and that the
dual of `y` read at the current after it is the dual of that typed letter (`lo (tr y M) yᵛ = lo' (ty M y)ᵛ`). Then the
cap of a letter against its dual at its current is the genuine cap of the dual of its typed letter (`capAtCur`), and the
cup of a gate is the genuine cup of the dual of its typed letter (`cupAtCur`). The words of the transport through a
word, given from its right end, are the words of its typed letters (`foldWordR_typed`, `foldDualR_typed`), and the
nested cap of the letters is the genuine cap of the duals of the typed letters (`foldCapR_typed_heq`). At a word whose
letters are its own typed letters at the states along it (`typedLetR tr ty Y.reverse N = Y.reverse`), the word before
the current is the word itself (`foldWord_typed`, `foldDual_typed`) and the cap of the word against its dual word is
the genuine cap of its dual word (`sigma_unbendCap_typed`). The caps and cups at their currents have the laws of the
genuine caps and cups (`forced_capAtCur`, `mapRep_capAtCur`, `forced_cupAtCur`, `mapRep_cupAtCur`, the diagonal law
`pieceCapT_capAtCur`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.NativeOwner
open RecordDatum
open SymPlGH.Record.Direct (Letter Word dualLetter OExpr Forced MapRep cupRep capRep castSource castTarget foldWord
  foldDual foldWordR foldDualR foldCapR unbendCap unbendCap_words reverse_foldWord wordCap readCap heq_id_of_eq
  heq_castSource heq_comp_of_heq heq_tensor_of_heq)

/-! ## The typed letters along a word -/

section Letters

variable {n : ℕ} (lo : ℕ → Letter → Fin n) (tr : Letter → ℕ → ℕ) (lo' : Letter → Fin n) (ty : ℕ → Letter → Letter)

/-- **The typed letters of a word given from its right end**, each the typed letter of its letter at the current on its
right. -/
def typedLetR (W : Word) (N : ℕ) : Word := PortNest.lettersAt tr (fun y M => ty M y) W N

/-- The typed letters of `y :: W` start with the type of `y` and continue from the transported
current. -/
theorem typedLetR_cons (y : Letter) (W : Word) (N : ℕ) :
    typedLetR tr ty (y :: W) N = ty N y :: typedLetR tr ty W (tr y N) := rfl

variable {lo tr lo' ty}

/-- **The letters of a word from its right end are those of its typed letters.** -/
theorem foldWordR_typed (hlo : ∀ M y, lo M y = lo' (ty M y)) (W : Word) (N : ℕ) :
    foldWordR lo tr W N = (typedLetR tr ty W N).map lo' := by
  unfold foldWordR typedLetR
  rw [PortNest.lettersAt_map]
  simp only [hlo]

/-- **The duals of the letters of a word from its right end are those of its typed letters.** -/
theorem foldDualR_typed (hfar : ∀ M y, lo (tr y M) (dualLetter y) = lo' (dualLetter (ty M y))) (W : Word) (N : ℕ) :
    foldDualR lo tr W N = ((typedLetR tr ty W N).map dualLetter).map lo' := by
  unfold foldDualR typedLetR
  rw [List.map_map, PortNest.lettersAt_map]
  simp only [Function.comp_apply, hfar]

/-- **At a word of its own typed letters the word before the current is the word.** -/
theorem foldWord_typed (hlo : ∀ M y, lo M y = lo' (ty M y)) {Y : Word} {N : ℕ}
    (hY : typedLetR tr ty Y.reverse N = Y.reverse) : foldWord lo tr Y N = Y.map lo' := by
  rw [← List.reverse_reverse (foldWord lo tr Y N), reverse_foldWord, foldWordR_typed hlo, hY]
  simp

/-- **At a word of its own typed letters the dual word of the transport is its genuine dual word.** -/
theorem foldDual_typed (hfar : ∀ M y, lo (tr y M) (dualLetter y) = lo' (dualLetter (ty M y))) {Y : Word} {N : ℕ}
    (hY : typedLetR tr ty Y.reverse N = Y.reverse) : foldDual lo tr Y N = (WordNode.dualWord Y).map lo' := by
  rw [foldDual, foldDualR_typed hfar, hY]
  simp [WordNode.dualWord, List.map_reverse, Function.comp_def]

end Letters

/-! ## The caps and cups at the currents -/

section Caps

variable {n : ℕ} {S : CouponSignature n} (lo : ℕ → Letter → Fin n) (tr : Letter → ℕ → ℕ) (lo' : Letter → Fin n)
  (ty : ℕ → Letter → Letter) (hlo : ∀ M y, lo M y = lo' (ty M y))
  (hfar : ∀ M y, lo (tr y M) (dualLetter y) = lo' (dualLetter (ty M y)))

/-- An equality of expressions with their words from equalities of the words and of the expressions. -/
theorem sigma_mk_of_heq {u v u' v' : List (Fin n)} (hu : u = u') (hv : v = v') {e : OExpr S u v} {e' : OExpr S u' v'}
    (he : HEq e e') : (⟨u, v, e⟩ : Σ u v, OExpr S u v) = ⟨u', v', e'⟩ := by
  subst hu hv
  cases he
  rfl

include hlo hfar in
/-- The lowered words of a cap at the current: `y` at the current, then its dual letter at the
    transported current. -/
theorem capAtCur_words (M : ℕ) (y : Letter) :
    [lo' (dualLetter (dualLetter (ty M y))), lo' (dualLetter (ty M y))] = [lo M y, lo (tr y M) (dualLetter y)] := by
  rw [hfar, hlo]
  simp [dualLetter]

include hlo hfar in
/-- The lowered words of a cup at the current: the dual letter of `y` at the transported current,
    then `y` at the current. -/
theorem cupAtCur_words (M : ℕ) (y : Letter) :
    [lo' (dualLetter (ty M y)), lo' (dualLetter (dualLetter (ty M y)))] = [lo (tr y M) (dualLetter y), lo M y] := by
  rw [hfar, hlo]
  simp [dualLetter]

/-- **The cap of a letter against its dual at its current, at the typed letters**: the genuine cap of the dual of its
typed letter. -/
def capAtCur (letterCap : ∀ a : Letter, OExpr S [lo' (dualLetter a), lo' a] []) (M : ℕ) (y : Letter) :
    OExpr S [lo M y, lo (tr y M) (dualLetter y)] [] :=
  castSource (capAtCur_words lo tr lo' ty hlo hfar M y) (letterCap (dualLetter (ty M y)))

/-- **The cup of a gate at its current, at the typed letters**: the genuine cup of the dual of its typed letter. -/
def cupAtCur (letterCup : ∀ a : Letter, OExpr S [] [lo' a, lo' (dualLetter a)]) (M : ℕ) (y : Letter) :
    OExpr S [] [lo (tr y M) (dualLetter y), lo M y] :=
  castTarget (cupAtCur_words lo tr lo' ty hlo hfar M y) (letterCup (dualLetter (ty M y)))

variable (letterCap : ∀ a : Letter, OExpr S [lo' (dualLetter a), lo' a] [])

/-- **The nested cap of the letters is the genuine cap of the duals of the typed letters**, as expressions with their
words. -/
theorem foldCapR_typed_heq : ∀ (W : Word) (M : ℕ),
    HEq (foldCapR lo tr (capAtCur lo tr lo' ty hlo hfar letterCap) W M)
      (wordCap lo' letterCap ((typedLetR tr ty W M).map dualLetter))
  | [], _ => HEq.rfl
  | y :: W, M => by
      have hA : (foldWordR lo tr W (tr y M)).reverse =
          (WordNode.dualWord ((typedLetR tr ty W (tr y M)).map dualLetter)).map lo' := by
        rw [foldWordR_typed hlo]
        simp [WordNode.dualWord, List.map_reverse, Function.comp_def]
      have hB : foldDualR lo tr W (tr y M) = ((typedLetR tr ty W (tr y M)).map dualLetter).map lo' :=
        foldDualR_typed hfar W (tr y M)
      have hy : [lo M y, lo (tr y M) (dualLetter y)] =
          [lo' (dualLetter (dualLetter (ty M y))), lo' (dualLetter (ty M y))] :=
        (capAtCur_words lo tr lo' ty hlo hfar M y).symm
      show HEq _ (wordCap lo' letterCap (dualLetter (ty M y) :: (typedLetR tr ty W (tr y M)).map dualLetter))
      refine (heq_castSource _ _).trans (HEq.trans ?_ (heq_castSource _ _).symm)
      refine heq_comp_of_heq (by rw [hA, hB, ← hy]) (by rw [hA, hB]) rfl ?_ ?_
      · exact heq_tensor_of_heq (by rw [hA, ← hy]) (by rw [hA]) hB hB
          (heq_tensor_of_heq hA hA hy rfl (heq_id_of_eq hA) (heq_castSource _ _)) (heq_id_of_eq hB)
      · exact (heq_castSource _ _).trans ((foldCapR_typed_heq W (tr y M)).trans (heq_castSource _ _).symm)

/-- **At a word of its own typed letters the cap of the word against its dual word is the genuine cap of its dual
word**, as expressions with their words. -/
theorem sigma_unbendCap_typed {Y : Word} {N : ℕ} (hY : typedLetR tr ty Y.reverse N = Y.reverse) :
    (⟨_, _, wordCap lo' letterCap (WordNode.dualWord Y)⟩ : Σ u v, OExpr S u v) =
      ⟨_, _, unbendCap lo tr (capAtCur lo tr lo' ty hlo hfar letterCap) Y N⟩ := by
  have hw : (WordNode.dualWord (WordNode.dualWord Y) ++ WordNode.dualWord Y).map lo' =
      foldWord lo tr Y N ++ foldDual lo tr Y N := by
    rw [SymPlGH.Record.Direct.dualWord_dualWord, List.map_append, foldWord_typed hlo hY, foldDual_typed hfar hY]
  have hd : (typedLetR tr ty Y.reverse N).map dualLetter = WordNode.dualWord Y := by
    rw [hY]
    simp [WordNode.dualWord]
  have he : HEq (wordCap lo' letterCap (WordNode.dualWord Y))
      (unbendCap lo tr (capAtCur lo tr lo' ty hlo hfar letterCap) Y N) := by
    have key := foldCapR_typed_heq lo tr lo' ty hlo hfar letterCap Y.reverse N
    rw [hd] at key
    exact key.symm.trans (heq_castSource _ _).symm
  exact sigma_mk_of_heq hw rfl he

end Caps

/-! ## The laws of the caps and cups at the currents -/

section Laws

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {lo : ℕ → Letter → Fin R.letters} {tr : Letter → ℕ → ℕ} {lo' : Letter → Fin R.letters} {ty : ℕ → Letter → Letter}
  (hlo : ∀ M y, lo M y = lo' (ty M y)) (hfar : ∀ M y, lo (tr y M) (dualLetter y) = lo' (dualLetter (ty M y)))
  {letterCup : ∀ a : Letter, OExpr R.signature [] [lo' a, lo' (dualLetter a)]}
  {letterCap : ∀ a : Letter, OExpr R.signature [lo' (dualLetter a), lo' a] []}

include hlo hfar in
/-- A cap at the current is forced when the letter caps are. -/
theorem forced_capAtCur (hF : ∀ a, Forced R laws (letterCap a)) (M : ℕ) (y : Letter) :
    Forced R laws (capAtCur lo tr lo' ty hlo hfar letterCap M y) :=
  (SymPlGH.Record.Direct.forced_castSource _ _).mpr (hF _)

include hlo hfar in
/-- A cup at the current is forced when the letter cups are. -/
theorem forced_cupAtCur (hF : ∀ a, Forced R laws (letterCup a)) (M : ℕ) (y : Letter) :
    Forced R laws (cupAtCur lo tr lo' ty hlo hfar letterCup M y) :=
  (SymPlGH.Record.Direct.forced_castTarget _ _).mpr (hF _)

include hlo hfar in
/-- A cap at the current is represented by the cap representation when the letter caps are. -/
theorem mapRep_capAtCur (caps : ∀ a, MapRep R.letterDim R.signatureMat (letterCap a) (capRep 1)) (M : ℕ) (y : Letter) :
    MapRep R.letterDim R.signatureMat (capAtCur lo tr lo' ty hlo hfar letterCap M y) (capRep 1) :=
  (SymPlGH.Record.Direct.mapRep_castSource _ _ _).mpr (caps _)

include hlo hfar in
/-- A cup at the current is represented by the cup representation when the letter cups are. -/
theorem mapRep_cupAtCur (cups : ∀ a, MapRep R.letterDim R.signatureMat (letterCup a) (cupRep 1)) (M : ℕ) (y : Letter) :
    MapRep R.letterDim R.signatureMat (cupAtCur lo tr lo' ty hlo hfar letterCup M y) (cupRep 1) :=
  (SymPlGH.Record.Direct.mapRep_castTarget _ _ _).mpr (cups _)

/-- **The diagonal law of the caps at their currents** (Lemma 13.23) at the typed letters: the read cap of a letter
against its dual at its current is the read cap of the dual of its typed letter. -/
theorem pieceCapT_capAtCur (hF : ∀ a, Forced R laws (letterCap a))
    (caps : ∀ a, MapRep R.letterDim R.signatureMat (letterCap a) (capRep 1))
    (hletter : ∀ a (p : ℕ → ℕ), p 0 ≠ p 1 → readCapT laws lo' letterCap hF [a] p = 0)
    (N : ℕ) (y : Letter) (p : ℕ → ℕ) (hp : p 0 ≠ p 1) :
    pieceCapT laws lo tr (capAtCur lo tr lo' ty hlo hfar letterCap) (forced_capAtCur hlo hfar hF) N y p = 0 := by
  classical
  have hW : (WordNode.dualWord [dualLetter (ty N y)] ++ [dualLetter (ty N y)]).map lo' =
      [lo N y, lo (tr y N) (dualLetter y)] := by
    rw [← capAtCur_words lo tr lo' ty hlo hfar N y]
    simp [WordNode.dualWord, dualLetter]
  have hFw := forced_wordCap_of lo' letterCap hF [dualLetter (ty N y)]
  have hFc : Forced R laws (castSource hW (wordCap lo' letterCap [dualLetter (ty N y)])) :=
    (SymPlGH.Record.Direct.forced_castSource _ _).mpr hFw
  obtain ⟨ℓc, hcc⟩ := exists_consistent_forced (laws := laws) _ hFc
  have ℓ1 := (exists_consistent_forced (laws := laws) _ (forced_capAtCur hlo hfar hF N y)).choose_spec
  -- equal values, so equal terms
  have hval : Expr.value R.letterDim R.signatureMat (capAtCur lo tr lo' ty hlo hfar letterCap N y) =
      Expr.value R.letterDim R.signatureMat (castSource hW (wordCap lo' letterCap [dualLetter (ty N y)])) := by
    have h1 := mapRep_capAtCur hlo hfar caps N y
    have h2 : MapRep R.letterDim R.signatureMat (castSource hW (wordCap lo' letterCap [dualLetter (ty N y)]))
        (capRep 1) :=
      (SymPlGH.Record.Direct.mapRep_castSource _ _ _).mpr
        (SymPlGH.Record.Direct.mapRep_wordCap (lo := lo') (letterCap := letterCap) caps [dualLetter (ty N y)])
    funext o i
    rw [h1 o i, h2 o i]
  have hterm : R.termOf laws (capAtCur lo tr lo' ty hlo hfar letterCap N y)
      (exists_consistent_forced (laws := laws) _ (forced_capAtCur hlo hfar hF N y)).choose =
      R.termOf laws (castSource hW (wordCap lo' letterCap [dualLetter (ty N y)])) ℓc :=
    eq_of_atUnit laws (R.term_leftLinear laws _ _) (R.term_leftLinear laws _ _)
      (unitOf_eq_of_value (forced_capAtCur hlo hfar hF N y) hFc ℓ1 hcc hval)
  obtain ⟨ℓw, hq, -, hci, -⟩ := castSource_labels (laws := laws) (couponOut := fun _ _ s => s) hW
    (wordCap lo' letterCap [dualLetter (ty N y)]) ℓc
  have hterm2 : R.termOf laws (castSource hW (wordCap lo' letterCap [dualLetter (ty N y)])) ℓc =
      ocast R hW rfl (capT laws lo' letterCap hF [dualLetter (ty N y)]) := by
    rw [termOf_castSource laws _ _ ℓc ℓw hq]
    unfold capT
    rw [termOf_forced_eq hFw (hci.mp hcc) (exists_consistent_forced (laws := laws) _ hFw).choose_spec]
  unfold pieceCapT
  rw [hterm, hterm2, ← ocast_oreadsAt laws hW p, ocomp_ocast_ocast]
  have h0 : ocomp laws (capT laws lo' letterCap hF [dualLetter (ty N y)]) (oreadsAt laws _ p) = 0 :=
    hletter (dualLetter (ty N y)) p hp
  rw [h0, ocast_zero]

end Laws

end SymPlGH.Evaluation.Odd.Record
