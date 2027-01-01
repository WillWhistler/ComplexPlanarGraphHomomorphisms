module

public import SymPlGH.Paper.Section14WrapCrossGateWord
public import SymPlGH.Paper.Section14PlusCrossWrapInj

/-!
# The typed gate of a crossing wrap by a string factors at matched slots (Lemma 14.51)

The typed image of the gate `wrapYGate eP cupE IR chiE` of a crossing wrap by a string (at the right lift `κ`, the
string after the crossings and the output word of the cups having the trivial permutation) is the gate of the typed
pieces: the typed identity of the port, the typed cups, the typed identities of the dual string and the typed crossings
(`exists_sigma_typedImage_wrapYGate`). So, when the typed identities have the value `1`, the typed cups factor at the
slots of the string and its dual and the typed crossings carry the slots of the string and factor, at every labels with
the reader values of the pieces of the labels `μ` of the gate, the readers of the output of the typed gate at those
slots factor through it (`typed_wrapYGate_fac`).

* `labelVals_comp_eq`, `labelVals_tensor_eq`, `labelVals_castSource_heq`: the reader values of the pieces;
* `exists_sigma_typedImage_wrapYGate`: **the typed gate is the gate of the typed pieces**;
* `typed_wrapYGate_fac`: **the typed gate factors at matched slots**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.StepsDiscs
open PlanarCounting.Statement (ExactFieldPresentation)

section Vals

variable {n : ℕ} {S : CouponSignature n} {G : Type} {readers : Fin n → ℕ}

/-- **The reader values of the two arms of composites with the same reader values**, the first arms of equal arity
(in two signatures). -/
theorem labelVals_comp_eq {n' : ℕ} {S' : CouponSignature n'} {readers' : Fin n' → ℕ} {u v w : List (Fin n)}
    {u' v' w' : List (Fin n')} {f : Expr S u v} {g : Expr S v w} {f' : Expr S' u' v'}
    {g' : Expr S' v' w'} {ℓ : Expr.Labels G readers (Expr.comp f g)}
    {ℓ' : Expr.Labels G readers' (Expr.comp f' g')} (ha : Expr.arity f = Expr.arity f')
    (h : labelVals (Expr.comp f g) ℓ = labelVals (Expr.comp f' g') ℓ') :
    labelVals f ℓ.2.1 = labelVals f' ℓ'.2.1 ∧ labelVals g ℓ.2.2 = labelVals g' ℓ'.2.2 := by
  have h' : labelVals f ℓ.2.1 ++ labelVals g ℓ.2.2 = labelVals f' ℓ'.2.1 ++ labelVals g' ℓ'.2.2 :=
    List.cons_injective h
  exact List.append_inj h' (by rw [length_labelVals, length_labelVals, ha])

/-- **The reader values of the two arms of tensor products with the same reader values**, the first arms of equal
arity (in two signatures). -/
theorem labelVals_tensor_eq {n' : ℕ} {S' : CouponSignature n'} {readers' : Fin n' → ℕ} {u v u₁ v₁ : List (Fin n)}
    {u' v' u₁' v₁' : List (Fin n')} {f : Expr S u v} {g : Expr S u₁ v₁}
    {f' : Expr S' u' v'} {g' : Expr S' u₁' v₁'} {ℓ : Expr.Labels G readers (Expr.tensor f g)}
    {ℓ' : Expr.Labels G readers' (Expr.tensor f' g')} (ha : Expr.arity f = Expr.arity f')
    (h : labelVals (Expr.tensor f g) ℓ = labelVals (Expr.tensor f' g') ℓ') :
    labelVals f ℓ.2.1 = labelVals f' ℓ'.2.1 ∧ labelVals g ℓ.2.2 = labelVals g' ℓ'.2.2 := by
  have h' : labelVals f ℓ.2.1 ++ labelVals g ℓ.2.2 = labelVals f' ℓ'.2.1 ++ labelVals g' ℓ'.2.2 :=
    List.cons_injective h
  exact List.append_inj h' (by rw [length_labelVals, length_labelVals, ha])

/-- **A cast of the source keeps the reader values**, at heterogeneously equal labels. -/
theorem labelVals_castSource_heq {u u' v : List (Fin n)} (h : u = u') (e : Expr S u v)
    (ℓ : Expr.Labels G readers (castSource h e)) (ℓe : Expr.Labels G readers e) (he : HEq ℓe ℓ) :
    labelVals (castSource h e) ℓ = labelVals e ℓe := by
  subst h
  cases he
  rfl

/-- The labels read off along a cast of the source are heterogeneously equal to the given ones. -/
theorem castSourceLabInv_heq {L : ExactFieldPresentation} {R : RecordDatum L} {readers : Fin n → ℕ}
    {u u' v : List (Fin n)} (h : u = u') (e : Expr S u v)
    (ℓ : Expr.Labels R.Perms readers (castSource h e)) : HEq (castSourceLabInv h e ℓ) ℓ := by
  subst h
  rfl

/-- The arity of a cast of the source. -/
theorem arity_castSource {u u' v : List (Fin n)} (h : u = u') (e : Expr S u v) :
    Expr.arity (castSource h e) = Expr.arity e := by
  subst h
  rfl

end Vals

section Typed

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n} {H : Type} [Group H]
  {T : LiftedLetters R n H} {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  (I : T.CouponImage mat)

/-- **The gate of a crossing wrap by a string is untwisted** when its pieces are. -/
theorem untwisted_wrapYGate {wP wP' up Lw Rd Cw : List (Fin n)} {eP : OExpr S wP wP'} {cupE : OExpr S [] Cw}
    {IR : OExpr S Rd Rd} {chiE : OExpr S (wP' ++ Lw) (Lw ++ up)} (h₁ : (wP' ++ Lw) ++ Rd = wP' ++ Cw)
    (heP : Expr.Untwisted T.σ eP) (hcu : Expr.Untwisted T.σ cupE) (hIR : Expr.Untwisted T.σ IR)
    (hchi : Expr.Untwisted T.σ chiE) : Expr.Untwisted T.σ (wrapYGate eP cupE IR chiE h₁) :=
  ⟨⟨heP, hcu⟩, (untwisted_castSource _ _).mpr ⟨hchi, hIR⟩⟩

theorem leftLift_eq_of_wordPerm {w : List (Fin n)} (h : wordPerm T.σ w = 1) (κ : H) : leftLift T.σ w κ = κ := by
  simp [leftLift, h]

/-- The typed input word of the crossings. -/
theorem typed_chi_in (κ : H) (wP Lw Rd : List (Fin n)) :
    T.word (wP ++ Lw) (leftLift T.σ (wP ++ Lw) (leftLift T.σ Rd κ)) =
      T.word wP (leftLift T.σ wP (leftLift T.σ (Lw ++ Rd) κ)) ++ T.word Lw (leftLift T.σ Lw (leftLift T.σ Rd κ)) := by
  rw [T.word_append, wordPerm_mul_leftLift_append, leftLift_append T.σ wP Lw, ← leftLift_append T.σ Lw Rd]

/-- The typed output word of the crossings, the string `up` having the trivial permutation. -/
theorem typed_chi_out (κ : H) (Lw up Rd : List (Fin n)) (hU : wordPerm T.σ up = 1) :
    T.word (Lw ++ up) (leftLift T.σ (Lw ++ up) (leftLift T.σ Rd κ)) =
      T.word Lw (leftLift T.σ Lw (leftLift T.σ Rd κ)) ++ T.word up (leftLift T.σ up (leftLift T.σ Rd κ)) := by
  rw [T.word_append, wordPerm_mul_leftLift_append, leftLift_append, leftLift_eq_of_wordPerm hU]

/-- The typed output word of the cups. -/
theorem typed_cup_out (κ : H) (Lw Rd : List (Fin n)) :
    T.word (Lw ++ Rd) (leftLift T.σ (Lw ++ Rd) κ) =
      T.word Lw (leftLift T.σ Lw (leftLift T.σ Rd κ)) ++ T.word Rd (leftLift T.σ Rd κ) := by
  rw [T.word_append, wordPerm_mul_leftLift_append, leftLift_append]

/-- **The typed gate of a crossing wrap by a string is the gate of the typed pieces** (Lemma 14.51): at the right lift
`κ`, the string `up` after the crossings having the trivial permutation, the typed image of `wrapYGate eP cupE IR chiE`
is `wrapYGate` of the typed identity of the port (at `leftLift (Lw ++ Rd) κ`), the typed cups and the typed identities
of the dual string (at `κ`) and the typed crossings (at `leftLift Rd κ`), read on the typed words. -/
theorem exists_sigma_typedImage_wrapYGate (κ : H) {wP up Lw Rd : List (Fin n)} (eP : OExpr S wP wP)
    (cupE : OExpr S [] (Lw ++ Rd)) (IR : OExpr S Rd Rd) (chiE : OExpr S (wP ++ Lw) (Lw ++ up))
    (h₁ : (wP ++ Lw) ++ Rd = wP ++ (Lw ++ Rd)) (hU : wordPerm T.σ up = 1)
    (heP : Expr.Untwisted T.σ eP) (hcu : Expr.Untwisted T.σ cupE) (hIR : Expr.Untwisted T.σ IR)
    (hchi : Expr.Untwisted T.σ chiE) :
    ∃ (chiES : OExpr R.signature (T.word wP (leftLift T.σ wP (leftLift T.σ (Lw ++ Rd) κ)) ++
          T.word Lw (leftLift T.σ Lw (leftLift T.σ Rd κ)))
        (T.word Lw (leftLift T.σ Lw (leftLift T.σ Rd κ)) ++ T.word up (leftLift T.σ up (leftLift T.σ Rd κ))))
      (h₁S : (T.word wP (leftLift T.σ wP (leftLift T.σ (Lw ++ Rd) κ)) ++
          T.word Lw (leftLift T.σ Lw (leftLift T.σ Rd κ))) ++ T.word Rd (leftLift T.σ Rd κ) =
        T.word wP (leftLift T.σ wP (leftLift T.σ (Lw ++ Rd) κ)) ++ T.word (Lw ++ Rd) (leftLift T.σ (Lw ++ Rd) κ)),
      (⟨_, _, chiES⟩ : Σ u v, OExpr R.signature u v) =
          ⟨_, _, LiftedLetters.typedImage I (leftLift T.σ Rd κ) chiE hchi⟩ ∧
        (⟨_, _, LiftedLetters.typedImage I κ (wrapYGate eP cupE IR chiE h₁)
            (untwisted_wrapYGate h₁ heP hcu hIR hchi)⟩ : Σ u v, OExpr R.signature u v) =
          ⟨_, _, wrapYGate (LiftedLetters.typedImage I (leftLift T.σ (Lw ++ Rd) κ) eP heP)
            (LiftedLetters.typedImage I κ cupE hcu) (LiftedLetters.typedImage I κ IR hIR) chiES h₁S⟩ := by
  have wI := typed_chi_in (T := T) κ wP Lw Rd
  have wO := typed_chi_out (T := T) κ Lw up Rd hU
  have wC := typed_cup_out (T := T) κ Lw Rd
  refine ⟨castSource wI (castTarget wO (LiftedLetters.typedImage I (leftLift T.σ Rd κ) chiE hchi)),
    by rw [wC, List.append_assoc], (sigma_castSource _ _).trans (sigma_castTarget _ _), ?_⟩
  refine sigma_comp (sigma_typedImage_tensor I κ eP cupE ⟨heP, hcu⟩) ?_
  refine (sigma_typedImage_castSource' I κ h₁ (Expr.tensor chiE IR) _ ⟨hchi, hIR⟩).trans ?_
  refine Eq.trans ?_ (sigma_castSource _ _).symm
  exact (sigma_typedImage_tensor I κ chiE IR ⟨hchi, hIR⟩).trans
    (sigma_tensor ((sigma_castSource wI _).trans (sigma_castTarget wO _)).symm rfl)

variable (laws : R.Laws) (readers : Fin n → ℕ) (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)

set_option maxHeartbeats 4000000 in
/-- **The typed gate of a crossing wrap by a string factors at matched slots** (Lemma 14.51): at the right lift `κ`,
the string `up` after the crossings having the trivial permutation, let the typed identity of the port and the typed
identities of the dual string have the value `1`, let the readers of the output of the typed cups at the slots `pIn` of
the string and `pR` of its dual factor through them, and let the typed crossings carry the readers of the string at
`pIn` to those at `pL` (the port word read at `o'`) and factor, at every consistent labels with the reader values of the
pieces of the labels `μ` of the gate. Then at the typed labels of `μ`, consistent, the readers of the output of the
typed gate at these slots factor through its value. -/
theorem typed_wrapYGate_fac (κ : H) {wP up Lw Rd Cw : List (Fin n)} (eP : OExpr S wP wP)
    (cupE : OExpr S [] Cw) (IR : OExpr S Rd Rd) (chiE : OExpr S (wP ++ Lw) (Lw ++ up))
    (h₁ : (wP ++ Lw) ++ Rd = wP ++ Cw) (hU : wordPerm T.σ up = 1)
    (heP : Expr.Untwisted T.σ eP) (hcu : Expr.Untwisted T.σ cupE) (hIR : Expr.Untwisted T.σ IR)
    (hchi : Expr.Untwisted T.σ chiE) (μ : Expr.Labels R.Perms readers (wrapYGate eP cupE IR chiE h₁))
    (hePv : ∀ ℓP, R.ConsistentNode laws (LiftedLetters.typedImage I (leftLift T.σ Cw κ) eP heP) ℓP →
      R.unitOf laws (LiftedLetters.typedImage I (leftLift T.σ Cw κ) eP heP) ℓP = 1)
    (hIRv : ∀ ℓI, R.ConsistentNode laws (LiftedLetters.typedImage I κ IR hIR) ℓI →
      R.unitOf laws (LiftedLetters.typedImage I κ IR hIR) ℓI = 1)
    (pL pIn pR o' : ℕ → Option ℕ)
    (hcupT : ∀ ℓc, R.ConsistentNode laws (LiftedLetters.typedImage I κ cupE hcu) ℓc →
      labelVals (LiftedLetters.typedImage I κ cupE hcu) ℓc = labelVals cupE μ.2.1.2.2 →
      CrossFac (R.selAtO laws (T.word Cw (leftLift T.σ Cw κ))
          (R.appendPosO (T.word Lw (leftLift T.σ Lw (leftLift T.σ Rd κ))) pIn pR))
        (R.unitOf laws (LiftedLetters.typedImage I κ cupE hcu) ℓc))
    (hχT : ∀ ℓχ, R.ConsistentNode laws (LiftedLetters.typedImage I (leftLift T.σ Rd κ) chiE hchi) ℓχ →
      labelVals (LiftedLetters.typedImage I (leftLift T.σ Rd κ) chiE hchi) ℓχ =
        labelVals chiE (castSourceLabInv h₁ _ μ.2.2).2.1 →
      ∃ oP : ℕ → Option ℕ,
        R.selAtO laws (T.word (Lw ++ up) (leftLift T.σ (Lw ++ up) (leftLift T.σ Rd κ)))
            (R.appendPosO (T.word Lw (leftLift T.σ Lw (leftLift T.σ Rd κ))) pL o') *
            R.unitOf laws (LiftedLetters.typedImage I (leftLift T.σ Rd κ) chiE hchi) ℓχ *
            R.selAtO laws (T.word (wP ++ Lw) (leftLift T.σ (wP ++ Lw) (leftLift T.σ Rd κ)))
              (R.appendPosO (T.word wP (leftLift T.σ wP (leftLift T.σ Cw κ))) oP pIn) =
          R.selAtO laws (T.word (Lw ++ up) (leftLift T.σ (Lw ++ up) (leftLift T.σ Rd κ)))
              (R.appendPosO (T.word Lw (leftLift T.σ Lw (leftLift T.σ Rd κ))) pL o') *
            R.unitOf laws (LiftedLetters.typedImage I (leftLift T.σ Rd κ) chiE hchi) ℓχ ∧
        CrossFac (R.selAtO laws (T.word (Lw ++ up) (leftLift T.σ (Lw ++ up) (leftLift T.σ Rd κ)))
            (R.appendPosO (T.word Lw (leftLift T.σ Lw (leftLift T.σ Rd κ))) pL o'))
          (R.unitOf laws (LiftedLetters.typedImage I (leftLift T.σ Rd κ) chiE hchi) ℓχ))
    (hcT : R.ConsistentNode laws (LiftedLetters.typedImage I κ (wrapYGate eP cupE IR chiE h₁)
        (untwisted_wrapYGate h₁ heP hcu hIR hchi))
      (LiftedLetters.typedLabel I readers hreaders κ _ (untwisted_wrapYGate h₁ heP hcu hIR hchi) μ)) :
    CrossFac (R.selAtO laws (T.word ((Lw ++ up) ++ Rd) (leftLift T.σ ((Lw ++ up) ++ Rd) κ))
        (R.appendPosO (T.word Lw (leftLift T.σ Lw (leftLift T.σ Rd κ)) ++
            T.word up (leftLift T.σ up (leftLift T.σ Rd κ)))
          (R.appendPosO (T.word Lw (leftLift T.σ Lw (leftLift T.σ Rd κ))) pL o') pR))
      (R.unitOf laws (LiftedLetters.typedImage I κ (wrapYGate eP cupE IR chiE h₁)
        (untwisted_wrapYGate h₁ heP hcu hIR hchi))
        (LiftedLetters.typedLabel I readers hreaders κ _ (untwisted_wrapYGate h₁ heP hcu hIR hchi) μ)) := by
  classical
  have hCw : Cw = Lw ++ Rd := List.append_cancel_left (h₁.symm.trans (List.append_assoc wP Lw Rd))
  subst hCw
  set LwT := T.word Lw (leftLift T.σ Lw (leftLift T.σ Rd κ)) with hLwT
  set upT := T.word up (leftLift T.σ up (leftLift T.σ Rd κ)) with hupT
  set wPT := T.word wP (leftLift T.σ wP (leftLift T.σ (Lw ++ Rd) κ)) with hwPT
  obtain ⟨chiES, h₁S, hχS, hG⟩ := exists_sigma_typedImage_wrapYGate I κ eP cupE IR chiE h₁ hU heP hcu hIR hchi
  refine transfer_sigma (fun u v e => ∀ ℓ, R.ConsistentNode laws e ℓ →
      labelVals e ℓ = labelVals (wrapYGate eP cupE IR chiE h₁) μ →
      CrossFac (R.selAtO laws v (R.appendPosO (LwT ++ upT) (R.appendPosO LwT pL o') pR)) (R.unitOf laws e ℓ))
    hG.symm ?_ _ hcT (labelVals_typedLabel I readers hreaders κ _ _ μ)
  intro ℓ hc hv
  have hχΦ := transfer_sigma (fun u v e => ∀ ℓχ, R.ConsistentNode laws e ℓχ →
      labelVals e ℓχ = labelVals chiE (castSourceLabInv h₁ _ μ.2.2).2.1 →
      ∃ oP : ℕ → Option ℕ,
        R.selAtO laws v (R.appendPosO LwT pL o') * R.unitOf laws e ℓχ * R.selAtO laws u (R.appendPosO wPT oP pIn) =
          R.selAtO laws v (R.appendPosO LwT pL o') * R.unitOf laws e ℓχ ∧
        CrossFac (R.selAtO laws v (R.appendPosO LwT pL o')) (R.unitOf laws e ℓχ)) hχS.symm hχT
  have hv' : labelVals (Expr.comp (Expr.tensor (LiftedLetters.typedImage I (leftLift T.σ (Lw ++ Rd) κ) eP heP)
        (LiftedLetters.typedImage I κ cupE hcu))
        (castSource h₁S (Expr.tensor chiES (LiftedLetters.typedImage I κ IR hIR)))) ℓ =
      labelVals (Expr.comp (Expr.tensor eP cupE) (castSource h₁ (Expr.tensor chiE IR))) μ := hv
  have hA1 : Expr.arity (Expr.tensor (LiftedLetters.typedImage I (leftLift T.σ (Lw ++ Rd) κ) eP heP)
      (LiftedLetters.typedImage I κ cupE hcu)) = Expr.arity (Expr.tensor eP cupE) := by
    show 1 + Expr.arity (LiftedLetters.typedImage I (leftLift T.σ (Lw ++ Rd) κ) eP heP) +
        Expr.arity (LiftedLetters.typedImage I κ cupE hcu) = 1 + Expr.arity eP + Expr.arity cupE
    rw [arity_typedImage, arity_typedImage]
  have hsplit := labelVals_comp_eq hA1 hv'
  have hsplitA := labelVals_tensor_eq (arity_typedImage I _ eP heP) hsplit.1
  refine wrapYGate_fac laws _ _ _ chiES h₁S hePv hIRv pL pIn pR o' ℓ
    (hcupT _ hc.1.2.1 hsplitA.2) (fun ℓe he hce => ?_) hc
  have hv2 : labelVals (Expr.tensor chiES (LiftedLetters.typedImage I κ IR hIR)) ℓe =
      labelVals (Expr.tensor chiE IR) (castSourceLabInv h₁ _ μ.2.2) := by
    rw [← labelVals_castSource_heq h₁S _ ℓ.2.2 ℓe he, hsplit.2]
    exact labelVals_castSource_heq h₁ _ μ.2.2 _ (castSourceLabInv_heq h₁ _ μ.2.2)
  have hchiA : Expr.arity chiES = Expr.arity chiE := by
    rw [← arity_typedImage I (leftLift T.σ Rd κ) chiE hchi]
    exact (congrArg (fun E : Σ u v, OExpr R.signature u v => Expr.arity E.2.2) hχS)
  exact hχΦ _ hce (labelVals_tensor_eq hchiA hv2).1

end Typed

section Range

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n} {H : Type} [Group H]
  {T : LiftedLetters R n H} {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  (I : T.CouponImage mat) (laws : R.Laws) (readers : Fin n → ℕ)
  (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)

/-- The labels of an expression from the labels of it with its target read along an equality. -/
def bandCastOutLabInv {u v v' : List (Fin n)} (h : v = v') (e : Expr S u v)
    (ℓ : Expr.Labels R.Perms readers (bandCastOut h e)) : Expr.Labels R.Perms readers e := by
  subst h
  exact ℓ

theorem bandCastOutLabInv_heq {u v v' : List (Fin n)} (h : v = v') (e : Expr S u v)
    (ℓ : Expr.Labels R.Perms readers (bandCastOut h e)) : HEq (bandCastOutLabInv readers h e ℓ) ℓ := by
  subst h
  rfl

/-- **A factoring of a typed expression passes to it with its target read along an equality.** -/
theorem typed_bandCastOut_fac (κ : H) {u v v' : List (Fin n)} (hQ : v = v') (G₀ : Expr S u v)
    (hG : Expr.Untwisted T.σ (bandCastOut hQ G₀)) (μ : Expr.Labels R.Perms readers (bandCastOut hQ G₀))
    (O : ℕ → Option ℕ)
    (H₀ : ∀ hG₀ : Expr.Untwisted T.σ G₀,
      R.ConsistentNode laws (LiftedLetters.typedImage I κ G₀ hG₀)
        (LiftedLetters.typedLabel I readers hreaders κ G₀ hG₀ (bandCastOutLabInv readers hQ G₀ μ)) →
      CrossFac (R.selAtO laws (T.word v (leftLift T.σ v κ)) O)
        (R.unitOf laws (LiftedLetters.typedImage I κ G₀ hG₀)
          (LiftedLetters.typedLabel I readers hreaders κ G₀ hG₀ (bandCastOutLabInv readers hQ G₀ μ))))
    (hcT : R.ConsistentNode laws (LiftedLetters.typedImage I κ (bandCastOut hQ G₀) hG)
      (LiftedLetters.typedLabel I readers hreaders κ _ hG μ)) :
    CrossFac (R.selAtO laws (T.word v' (leftLift T.σ v' κ)) O)
      (R.unitOf laws (LiftedLetters.typedImage I κ (bandCastOut hQ G₀) hG)
        (LiftedLetters.typedLabel I readers hreaders κ _ hG μ)) := by
  subst hQ
  exact H₀ hG hcT

/-- The target word of a crossing wrap by a string `x :: X`, regrouped at its outer letter. -/
theorem wrapYGate_untwisted_cast {wP up Lw Rd Cw V : List (Fin n)} {eP : OExpr S wP wP} {cupE : OExpr S [] Cw}
    {IR : OExpr S Rd Rd} {chiE : OExpr S (wP ++ Lw) (Lw ++ up)} (h₁ : (wP ++ Lw) ++ Rd = wP ++ Cw)
    (hQ : (Lw ++ up) ++ Rd = V) (h : Expr.Untwisted T.σ (wrapYGate eP cupE IR chiE h₁)) :
    Expr.Untwisted T.σ (bandCastOut hQ (wrapYGate eP cupE IR chiE h₁)) := by
  subst hQ
  exact h

end Range

section Gate

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n} {H : Type} [Group H]
  {T : LiftedLetters R n H} {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  (I : T.CouponImage mat) (laws : R.Laws) (readers : Fin n → ℕ)
  (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) {A : H → Matrix R.Reg R.Reg L.K}
  {act : H → R.Perms → R.Perms}

/-- The slots of the output of the gate of a crossing wrap by a string `x :: X` read off the lengths: the string at
`pL`, the port of the disc unread, the dual string at `pR`. -/
theorem appendPosO_gate_eq (Lw' up' : List (Fin R.letters)) (pL pR : ℕ → Option ℕ) (k : ℕ) :
    R.appendPosO (Lw' ++ up') (R.appendPosO Lw' pL (fun _ => none)) pR k =
      if k < Lw'.length then pL k else if k < Lw'.length + up'.length then none
        else pR (k - (Lw'.length + up'.length)) := by
  unfold RecordDatum.appendPosO
  simp only [List.length_append]
  by_cases h1 : k < Lw'.length
  · simp [h1, show k < Lw'.length + up'.length by omega]
  · simp [h1]

set_option maxHeartbeats 8000000 in
/-- **The gate premise of (14.wrap) at a crossing wrap by a string** (Lemma 14.51, the form `WrapSelQ … (CrossMidQ mid
o)` of `stationRow_wrapYE_ne_zero_iff`): at the right lift `ρ`, the string `u` after the crossings having the trivial
permutation, at lift-consistent labels `μ` of the gate `bandCastOut hQ (wrapYGate eP cupE IR chiE h₁)` of the wrap by
`x :: X`, let the typed identities of the port and of the dual string have the value `1`, let the typed cups factor at
the slots `pIn` of the string and `pR` of its dual and let the typed crossings carry the slots `pIn` of the string to
`pL` and factor, at every consistent labels with the reader values of the pieces of `μ`. When the outer left letter is
read at `pL 0` at its number `i` moved back by `g`, the inner left letters at `pL (k + 1) = oL k`, the inner right
letters at `pR k = oR k` and the outer right letter at its number `j`, the summed readers of the selected words of the
output of the gate reading the outer letter at `i` moved back by `g`, the middle word at the positions `o` of the inner
letters (`CrossMidQ`) and the dual letter at `j` factor through the value of the gate at the lifts. -/
theorem wrapYGate_hgate (hA : TwistLaws R A act) (ρ : H) {ι : Type} {fa fb : ι → Fin n} {wP u Cw wX : List (Fin n)}
    (x : ι) (X : List ι) (eP : OExpr S wP wP) (cupE : OExpr S [] Cw)
    (IR : OExpr S (bandRightW fb (x :: X)) (bandRightW fb (x :: X)))
    (chiE : OExpr S (wP ++ bandLeftW fa (x :: X)) (bandLeftW fa (x :: X) ++ u))
    (h₁ : (wP ++ bandLeftW fa (x :: X)) ++ bandRightW fb (x :: X) = wP ++ Cw)
    (hQ : (bandLeftW fa (x :: X) ++ u) ++ bandRightW fb (x :: X) =
      [fa x] ++ ((bandLeftW fa X ++ (u ++ bandRightW fb X)) ++ [fb x]))
    (hU : wordPerm T.σ u = 1) (heP : Expr.Untwisted T.σ eP) (hcu : Expr.Untwisted T.σ cupE)
    (hIR : Expr.Untwisted T.σ IR) (hchi : Expr.Untwisted T.σ chiE)
    (μ : Expr.Labels R.Perms readers (bandCastOut hQ (wrapYGate eP cupE IR chiE h₁)))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
      (bandCastOut hQ (wrapYGate eP cupE IR chiE h₁)) μ)
    (hePv : ∀ ℓP, R.ConsistentNode laws (LiftedLetters.typedImage I (leftLift T.σ Cw ρ) eP heP) ℓP →
      R.unitOf laws (LiftedLetters.typedImage I (leftLift T.σ Cw ρ) eP heP) ℓP = 1)
    (hIRv : ∀ ℓI, R.ConsistentNode laws (LiftedLetters.typedImage I ρ IR hIR) ℓI →
      R.unitOf laws (LiftedLetters.typedImage I ρ IR hIR) ℓI = 1)
    (pL pIn pR : ℕ → Option ℕ)
    (hcupT : ∀ ℓc, R.ConsistentNode laws (LiftedLetters.typedImage I ρ cupE hcu) ℓc →
      labelVals (LiftedLetters.typedImage I ρ cupE hcu) ℓc =
        labelVals cupE (bandCastOutLabInv readers hQ _ μ).2.1.2.2 →
      CrossFac (R.selAtO laws (T.word Cw (leftLift T.σ Cw ρ))
          (R.appendPosO (T.word (bandLeftW fa (x :: X))
            (leftLift T.σ (bandLeftW fa (x :: X)) (leftLift T.σ (bandRightW fb (x :: X)) ρ))) pIn pR))
        (R.unitOf laws (LiftedLetters.typedImage I ρ cupE hcu) ℓc))
    (hχT : ∀ ℓχ, R.ConsistentNode laws
        (LiftedLetters.typedImage I (leftLift T.σ (bandRightW fb (x :: X)) ρ) chiE hchi) ℓχ →
      labelVals (LiftedLetters.typedImage I (leftLift T.σ (bandRightW fb (x :: X)) ρ) chiE hchi) ℓχ =
        labelVals chiE (castSourceLabInv h₁ _ (bandCastOutLabInv readers hQ _ μ).2.2).2.1 →
      ∃ oP : ℕ → Option ℕ,
        R.selAtO laws (T.word (bandLeftW fa (x :: X) ++ u)
              (leftLift T.σ (bandLeftW fa (x :: X) ++ u) (leftLift T.σ (bandRightW fb (x :: X)) ρ)))
            (R.appendPosO (T.word (bandLeftW fa (x :: X))
              (leftLift T.σ (bandLeftW fa (x :: X)) (leftLift T.σ (bandRightW fb (x :: X)) ρ))) pL (fun _ => none)) *
            R.unitOf laws (LiftedLetters.typedImage I (leftLift T.σ (bandRightW fb (x :: X)) ρ) chiE hchi) ℓχ *
            R.selAtO laws (T.word (wP ++ bandLeftW fa (x :: X))
                (leftLift T.σ (wP ++ bandLeftW fa (x :: X)) (leftLift T.σ (bandRightW fb (x :: X)) ρ)))
              (R.appendPosO (T.word wP (leftLift T.σ wP (leftLift T.σ Cw ρ))) oP pIn) =
          R.selAtO laws (T.word (bandLeftW fa (x :: X) ++ u)
              (leftLift T.σ (bandLeftW fa (x :: X) ++ u) (leftLift T.σ (bandRightW fb (x :: X)) ρ)))
            (R.appendPosO (T.word (bandLeftW fa (x :: X))
              (leftLift T.σ (bandLeftW fa (x :: X)) (leftLift T.σ (bandRightW fb (x :: X)) ρ))) pL (fun _ => none)) *
            R.unitOf laws (LiftedLetters.typedImage I (leftLift T.σ (bandRightW fb (x :: X)) ρ) chiE hchi) ℓχ ∧
        CrossFac (R.selAtO laws (T.word (bandLeftW fa (x :: X) ++ u)
              (leftLift T.σ (bandLeftW fa (x :: X) ++ u) (leftLift T.σ (bandRightW fb (x :: X)) ρ)))
            (R.appendPosO (T.word (bandLeftW fa (x :: X))
              (leftLift T.σ (bandLeftW fa (x :: X)) (leftLift T.σ (bandRightW fb (x :: X)) ρ))) pL (fun _ => none)))
          (R.unitOf laws (LiftedLetters.typedImage I (leftLift T.σ (bandRightW fb (x :: X)) ρ) chiE hchi) ℓχ))
    (i : Fin (readers (fa x))) (j : Fin (readers (fb x))) (g : R.Perms)
    (mid Lt Ut : List (Fin R.letters)) (hmid : mid.length = X.length + (u.length + X.length))
    (hLt : Lt.length = X.length) (hUt : Ut.length = u.length) (oL oR : ℕ → Option ℕ)
    (hpL : ∀ k < X.length + 1, pL k = if k = 0 then some ((T.moveSel readers hreaders g⁻¹
      (leftLift T.σ [fa x] (leftLift T.σ (wX ++ [fb x]) ρ)) [⟨fa x, i⟩]).pos 0) else oL (k - 1))
    (hpR : ∀ k < X.length + 1, pR k = if k < X.length then oR k else some j.val) :
    ∃ Z, R.selOn laws _ (WrapSelQ T readers hreaders ρ (bandLeftW fa X ++ (u ++ bandRightW fb X)) wX (fa x) (fb x)
          i j g (CrossMidQ mid (R.appendPosO Lt oL (R.appendPosO Ut (fun _ => none) oR)))) *
        (T.typedVal laws mat A readers hreaders (leftLift T.σ (wP ++ []) ρ * 1) ρ
          (bandCastOut hQ (wrapYGate eP cupE IR chiE h₁)) μ 1 1 * Z) =
      R.selOn laws _ (WrapSelQ T readers hreaders ρ (bandLeftW fa X ++ (u ++ bandRightW fb X)) wX (fa x) (fb x)
          i j g (CrossMidQ mid (R.appendPosO Lt oL (R.appendPosO Ut (fun _ => none) oR)))) := by
  classical
  set LwT := T.word (bandLeftW fa (x :: X))
    (leftLift T.σ (bandLeftW fa (x :: X)) (leftLift T.σ (bandRightW fb (x :: X)) ρ)) with hLwT
  set upT := T.word u (leftLift T.σ u (leftLift T.σ (bandRightW fb (x :: X)) ρ)) with hupT
  have hG0 := untwisted_wrapYGate h₁ heP hcu hIR hchi
  have hG := wrapYGate_untwisted_cast h₁ hQ hG0
  have hcT := (LiftedLetters.liftConsistentNode_iff_typed I laws readers hreaders A hA.one act
    (RecordDatum.one_act laws hA) ρ _ hG μ).mp hc
  have hfac := typed_bandCastOut_fac I laws readers hreaders ρ hQ _ hG μ
    (R.appendPosO (LwT ++ upT) (R.appendPosO LwT pL (fun _ => none)) pR)
    (fun hG₀ hc₀ => typed_wrapYGate_fac I laws readers hreaders ρ eP cupE IR chiE h₁ hU heP hcu hIR hchi _ hePv hIRv
      pL pIn pR (fun _ => none) hcupT hχT hc₀) hcT
  have hLw : LwT.length = X.length + 1 := by rw [hLwT, T.length_word]; simp [bandLeftW]
  have hup : upT.length = u.length := by rw [hupT, T.length_word]
  refine T.typedVal_range_of_typed I hA ρ _ hG μ _ ?_ _ 1 1
  refine crossFac_of_absorb (R.selOn_mul_selAtO laws _ _ _ fun s hs => ?_) hfac
  obtain ⟨σ, hsσ, hQσ⟩ := hs
  set A₀ := T.selWord readers hreaders (T.moveSel readers hreaders g⁻¹
    (leftLift T.σ [fa x] (leftLift T.σ (wX ++ [fb x]) ρ)) [⟨fa x, i⟩])
    (leftLift T.σ ([fa x] ++ ((bandLeftW fa X ++ (u ++ bandRightW fb X)) ++ [fb x])) ρ) with hA₀
  have hA1 : A₀.length = 1 := by simp [hA₀, LiftedLetters.selWord, LiftedLetters.moveSel]
  have hslen : s.1.length = X.length + (u.length + X.length) + 2 := by
    have h2 := congrArg List.length s.2
    simp only [SelWord.letters, List.length_map, T.length_word] at h2
    rw [h2]
    simp [bandLeftW, bandRightW_eq_reverse]
    omega
  have hσlen : σ.length = X.length + (u.length + X.length) := by
    have h3 := congrArg List.length hsσ
    simp only [List.length_append, hA1, List.length_singleton] at h3
    omega
  intro k hk
  rw [appendPosO_gate_eq, hLw, hup, hsσ]
  have hVl : k < X.length + (u.length + X.length) + 2 := by
    have h2 := congrArg List.length s.2
    simp only [SelWord.letters, List.length_map] at h2
    omega
  rcases k with _ | k
  · right
    rw [if_pos (by omega), hpL 0 (by omega), if_pos rfl, selPosOf_append_lt _ _ (by omega), hA₀, T.posOf_selWord]
  · have hpos : R.posOf (A₀ ++ (σ ++ [wrapSlot T readers hreaders (leftLift T.σ [fb x] ρ) (fb x) j])) (k + 1) =
        R.posOf (σ ++ [wrapSlot T readers hreaders (leftLift T.σ [fb x] ρ) (fb x) j]) k := by
      rw [selPosOf_append_ge _ _ (by omega), hA1]
      rfl
    rw [hpos]
    by_cases hkX : k < X.length + (u.length + X.length)
    · have hq := hQσ k (by omega)
      rw [selPosOf_append_lt _ _ (by omega)]
      unfold RecordDatum.appendPosO at hq
      rw [hLt, hUt] at hq
      by_cases h1 : k + 1 < X.length + 1
      · rw [if_pos h1, hpL (k + 1) h1, if_neg (by omega), show k + 1 - 1 = k by omega]
        rwa [if_pos (by omega)] at hq
      · rw [if_neg h1]
        by_cases h2 : k + 1 < X.length + 1 + u.length
        · rw [if_pos h2]
          exact Or.inl rfl
        · rw [if_neg h2, hpR _ (by omega), if_pos (by omega)]
          rw [if_neg (by omega), if_neg (by omega)] at hq
          rwa [show k + 1 - (X.length + 1 + u.length) = k - X.length - u.length by omega]
    · have hk' : k = X.length + (u.length + X.length) := by omega
      subst hk'
      rw [if_neg (by omega), if_neg (by omega), hpR _ (by omega), if_neg (by omega),
        selPosOf_append_ge _ _ (by omega), hσlen, Nat.sub_self]
      right
      simp [RecordDatum.posOf, wrapSlot]

end Gate

end SymPlGH.Paper.Section14Record
