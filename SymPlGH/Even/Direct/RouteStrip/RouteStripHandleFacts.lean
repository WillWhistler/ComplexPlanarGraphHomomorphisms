module

public import SymPlGH.Even.Direct.RouteStrip.RouteStripWordMapAt
public import SymPlGH.Even.Direct.Route.RouteTermTables
public import SymPlGH.Evaluation.Odd.Record.Row.RowWalkFields

/-!
# The facts of the strip coupon of a word subdivision of a core of the route

See Lemmas 14.36 and 14.37, with Lemma 13.25.

At a word subdivision read over the expansion of the datum with unread rail caps, the strip coupon expands to the entry
of the table at its ports, and the input of the subdivision is the input word of that entry
(`strip_table_of_expand`). Along the walk of a text every visited node reads an input with the letters of its input
word when every node outputs the letters of its output word (`rowVisits_letters_in`). The target of a strip coupon is
its far word, the enlarged leg port and the dual far word, so its length is twice the length of the strip node plus
that of the source (`strip_target_length`). With the labels of the coupon read from the turns of the oracle
(`routeQt_slotLabels_isSome`) these give the facts of the strip coupon in `routeStripWordMap_at`
(`RouteStripRows.routeStripWordMap_route`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen
  SymPlGH.Statement
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The entry of the strip coupon -/

section Entry

variable {L : ExactFieldPresentation} {R : RecordDatum L} (lo₀ : Letter → Fin R.letters)
  (hd₀ : ∀ a, lo₀ (dualLetter a) = R.dual (lo₀ a)) (rail : Letter → Bool)
  (table₀ : ℕ → (u v : Word) → Option (OExpr R.signature (u.map lo₀) (v.map lo₀))) (ws : WordProgram)

/-- **The strip coupon of a composite expands to the entry of the table at its ports** (Lemma 14.37), over the expansion
of the datum with unread rail caps, and the input of the composite is the input word of the coupon. -/
theorem strip_table_of_expand {l : ℕ} {a b : ℕ × Bool} {g : CExpr R.signature} {E : Σ u v, OExpr R.signature u v}
    {ps : List ℕ} (hE : CExpr.expandVars (datumExpansionAt lo₀ hd₀ rail table₀) ws (.comp (.table l a b) g) =
      some (E, ps)) :
    (∃ e, table₀ l (portWordAt ws a) (portWordAt ws b) = some e) ∧ E.1 = (portWordAt ws a).map lo₀ := by
  obtain ⟨u, v, w, e, e', pf, pg, hf, -, rfl, -⟩ := expandVars_comp_inv hE
  simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at hf
  obtain ⟨e₀, he₀, hEq, -⟩ := hf
  refine ⟨⟨e₀, he₀⟩, ?_⟩
  have := congrArg Sigma.fst hEq
  exact this.symm

end Entry

/-! ## The letters of the inputs along the walk -/

section Inputs

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n} {H : Type} [Group H]
  (readers : Fin n → ℕ) {d : ℕ} (code : R.Perms ↪ Fin d) (act : H → R.Perms → R.Perms) (inProgram outP : CExpr S → H)
  (ws : WordProgram)
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  {Z : Type} (AL : Z → LiftSelAlg n readers R.Perms H mv)
  (HoutL : (z : Z) → CExpr S → List (Fin d) → ℕ → H → (AL z).Sel → (AL z).Sel)
  (carries : Fin S.coupons → Bool) (island : CExpr S → Bool) (X : CompressedExpansion S) (D : Z → Prop)

/-- **Every visited node reads an input with the letters of its input word** (Lemmas 13.25, 14.36 and 14.37): when the
root does and every visited node outputs the letters of its output word, and the moves keep the letters: the first arm
of a composite reads the input of the composite, the second the output of the first, and the arms of a tensor product
the two parts of the input. -/
theorem rowVisits_letters_in (v₀ : RowVisit S H Z (fun z => (AL z).Sel) d)
    (hroot : ∃ E ps, CExpr.expandVars X ws v₀.node = some (E, ps))
    (hin₀ : ∀ z, D z → ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws v₀.node = some (E, ps) →
      TSel.letters ((AL z).den (v₀.σ z)) = E.1)
    (hletv : ∀ v, RowVisits code act inProgram outP ws AL HoutL carries island v₀ v → ∀ z, D z →
      ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws v.node = some (E, ps) →
        TSel.letters (v.outSel readers code act inProgram outP ws AL HoutL z) = E.2.1)
    (hmv : ∀ z g l (τ : (AL z).Sel), TSel.letters ((AL z).den ((AL z).move g l τ)) = TSel.letters ((AL z).den τ)) :
    ∀ v, RowVisits code act inProgram outP ws AL HoutL carries island v₀ v → ∀ z, D z →
      ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws v.node = some (E, ps) →
        TSel.letters ((AL z).den (v.σ z)) = E.1 := by
  intro v hv
  induction hv with
  | root => exact hin₀
  | @compL v f g hv hc hni ih =>
      intro z hz E ps hE
      obtain ⟨E₀, ps₀, hE₀⟩ := expands_of_rowVisits code act inProgram outP ws AL HoutL carries island X v₀ hroot _ hv
      have h₀ := ih z hz hE₀
      rw [hc] at hE₀
      obtain ⟨u, v', w, e, e', pf, pg, hf, -, rfl, -⟩ := expandVars_comp_inv hE₀
      have hE' : CExpr.expandVars X ws f = some (E, ps) := hE
      rw [hf] at hE'
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hE').symm
      exact h₀
  | @compR v f g hv hc hni ih =>
      intro z hz E ps hE
      obtain ⟨E₀, ps₀, hE₀⟩ := expands_of_rowVisits code act inProgram outP ws AL HoutL carries island X v₀ hroot _ hv
      rw [hc] at hE₀
      obtain ⟨u, v', w, e, e', pf, pg, hf, hg, rfl, -⟩ := expandVars_comp_inv hE₀
      have hl := hletv _ (RowVisits.compL hv hc hni) z hz (E := ⟨u, v', e⟩) hf
      have hE' : CExpr.expandVars X ws g = some (E, ps) := hE
      rw [hg] at hE'
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hE').symm
      exact hl
  | @tensorL v f g hv hc ih =>
      intro z hz E ps hE
      obtain ⟨E₀, ps₀, hE₀⟩ := expands_of_rowVisits code act inProgram outP ws AL HoutL carries island X v₀ hroot _ hv
      have h₀ := ih z hz hE₀
      rw [hc] at hE₀
      obtain ⟨u, v', u', v'', e, e', pf, pg, hf, -, rfl, -⟩ := expandVars_tensor_inv hE₀
      have hE' : CExpr.expandVars X ws f = some (E, ps) := hE
      rw [hf] at hE'
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hE').symm
      have hk := inLen_spec X ws f hf
      show TSel.letters ((AL z).den ((AL z).move _ _ ((AL z).take (inLen ws f) (v.σ z)))) = u
      rw [hmv, (AL z).den_take, TSel.letters, List.map_take, ← TSel.letters, h₀, ← hk]
      exact List.take_left
  | @tensorR v f g hv hc ih =>
      intro z hz E ps hE
      obtain ⟨E₀, ps₀, hE₀⟩ := expands_of_rowVisits code act inProgram outP ws AL HoutL carries island X v₀ hroot _ hv
      have h₀ := ih z hz hE₀
      rw [hc] at hE₀
      obtain ⟨u, v', u', v'', e, e', pf, pg, hf, hg, rfl, -⟩ := expandVars_tensor_inv hE₀
      have hE' : CExpr.expandVars X ws g = some (E, ps) := hE
      rw [hg] at hE'
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hE').symm
      have hk := inLen_spec X ws f hf
      show TSel.letters ((AL z).den ((AL z).drop (inLen ws f) (v.σ z))) = u'
      rw [(AL z).den_drop, TSel.letters, List.map_drop, ← TSel.letters, h₀, ← hk]
      exact List.drop_left

/-- **The moves at the lifts keep the letters of the selected words.** -/
theorem letters_den_moveSel {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H]
    (T : LiftedLetters R n H) (readers : Fin n → ℕ) (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)
    (AL : LiftSelAlg n readers R.Perms H (T.moveSel readers hreaders)) (g : R.Perms) (l : H) (τ : AL.Sel) :
    TSel.letters (AL.den (AL.move g l τ)) = TSel.letters (AL.den τ) := by
  rw [AL.den_move]
  exact T.letters_moveSel readers hreaders g l _

end Inputs

/-! ## The length of the target of a strip coupon -/

/-- **The target of a strip coupon has twice the length of its strip node and the length of its source** (CutGraph step
416): the source is the enlarged leg port and the target the far word, the leg port and the dual far word, the far word
having the letters of the node. -/
theorem strip_target_length {ws : WordProgram} {a b : ℕ × Bool} {A : ℕ} {Y : Word}
    (ha : portWordAt ws a = enlargedLegWord A) (hb : portWordAt ws b = Y ++ (enlargedLegWord A ++ WordNode.dualWord Y))
    (P : DecoProgram) {n : ℕ} (lo : Letter → Fin n) (j : ℕ) (o : Bool)
    (hY : ((decoWordAt P j o).map Prod.fst).map lo = Y.map lo) :
    (portWordAt ws b).length = P.len j + ((portWordAt ws a).length + P.len j) := by
  have h := congrArg List.length hY
  simp only [List.length_map, length_decoWordAt] at h
  rw [hb, ha, h]
  simp [WordNode.dualWord]

/-! ## The strip word map at the route with the facts of the strip coupon -/

section Route

variable {R : Type} [Fintype R] [DecidableEq R] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e (typedNames R names) (typedDimOf dimOf)) {L : ExactFieldPresentation} (f : ℂ → L.K)
  (conj : L.K →+* L.K) (s : Letter → Equiv.Perm R) (laws : (C.datum f conj).Laws) {q : ℕ}
  (CL : RecordCodeLegs (C.datum f conj) laws q) (C₀ : EvenDatumCore K' e names dimOf)
  (A : Equiv.Perm R → Matrix (C.datum f conj).Reg (C.datum f conj).Reg L.K)
  (act : Equiv.Perm R → (C.datum f conj).Perms → (C.datum f conj).Perms)
  (readers : Fin (2 * names.length) → ℕ)
  (hreaders : ∀ l a, (C.datum f conj).readerCount ((routeLifted C f conj s).lo l a) = readers a)
  {d : ℕ} (code : (C.datum f conj).Perms ↪ Fin d) (hr : ∀ a, readers a ≤ d)
  (K : LoopCaps (C.datum f conj) laws (routeLifted C f conj s) (routeSignatureM C₀ f conj) (routeMatM C₀ f conj) A)
  {M : MoritaLines (C.datum f conj) laws} {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize)
  {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {d' : ℕ}
  {mv : (C.datum f conj).Perms → Equiv.Perm R → TSel readers → TSel readers}
  {N : ℕ} (Wk : CoreWalk (C.datum f conj) (routeSignatureM C₀ f conj) (Equiv.Perm R) d' mv (Fin N → Fin q))
  (Ev : CoreEval Wk M hsize Λ val)
  (ok : Equiv.Perm R → Fin M.blocks → Prop) (D : (Fin N → Fin q) → Prop) (op : Fin q → Fin q → Fin q → Fin q)
  (un : Fin (C.datum f conj).letters → Fin (2 * names.length))
  (hun : ∀ x, (C.datum f conj).readerCount x = readers (un x))
  (hunlo : ∀ l a, un ((routeLifted C f conj s).lo l a) = a)
  (lo : Letter → Fin (2 * names.length)) (tl : Letter → Equiv.Perm R → Letter) (P : DecoProgram)
  (DT : (Fin N → Fin q) → DecoReading (C.datum f conj))
  (hmate : ∀ x, (routeLifted C f conj s).σ (lo (dualLetter x)) = ((routeLifted C f conj s).σ (lo x))⁻¹)
  (hdl : ∀ x l, tl (dualLetter x) ((routeLifted C f conj s).σ (lo x) * l) = dualLetter (tl x l))
  (hlo : ∀ z x l, (DT z).lo (tl x l) = (routeLifted C f conj s).lo l (lo x))
  (hS' : (routeLifted C f conj s).ActsOnSorts readers hreaders Wk.act)
  (hcons : ∀ z (a : ℕ) (m : (C.datum f conj).Perms) (b : Bool),
    SelWord.letters (DecoSel.den (typedDecoProgram (routeLifted C f conj s) lo tl P) (DT z) (.ref a m b)) =
      (routeLifted C f conj s).word ((SelWord.letters (DecoSel.den (typedDecoProgram (routeLifted C f conj s) lo tl P)
        (DT z) (.ref a m b))).map un) (refLift (routeLifted C f conj s) un (typedDecoProgram (routeLifted C f conj s)
          lo tl P) (DT z) a b))
  {mat : ∀ k, Matrix (WordIdx (routeLifted C f conj s).dim ((routeSignatureM C₀ f conj).output k))
    (WordIdx (routeLifted C f conj s).dim ((routeSignatureM C₀ f conj).input k)) L.K}
  (I : (routeLifted C f conj s).CouponImage mat) (lo₀ : Letter → Fin (2 * names.length))
  (table₀ : ℕ → (u v : Word) → Option (OExpr (routeSignatureM C₀ f conj) (u.map lo₀) (v.map lo₀)))
  (couponOut : Fin (C.datum f conj).signature.coupons → (C.datum f conj).Perms → SelWord (C.datum f conj) →
    SelWord (C.datum f conj))
  (cl : ℕ → Fin (C.datum f conj).letters) (tr : Letter → ℕ → ℕ) (trLabel : ℕ)
  (hr' : ∀ a, (C.datum f conj).readerCount a ≤ d')
  (couponOutL : Equiv.Perm R → Fin (routeSignatureM C₀ f conj).coupons → (C.datum f conj).Perms → TSel readers →
    TSel readers)
  (stripL : ℕ → Bool) (Or Ir : ℕ → DecoSel (C.datum f conj) (C.datum f conj).Perms)
  (hd₀ : ∀ x, lo₀ (dualLetter x) = (C₀.datum f conj).withMirrors.dual (lo₀ x)) (rail : Letter → Bool)
  (lo' : Letter → Fin (C.datum f conj).letters) (hrL : ∀ a, readers a ≤ d')
  (wp : CExpr (routeSignatureM C₀ f conj) → List ℕ)


end Route

end SymPlGH.Record.Direct
