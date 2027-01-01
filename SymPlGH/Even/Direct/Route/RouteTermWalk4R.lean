module

public import SymPlGH.Even.Direct.Route.RouteTermWalk4

/-!
# The facts of the walk at four tuples for the handle retyped at its output

Lemmas 14.36 and 14.37, at the typed datum, read in the labelled frame of
Lemmas 14.24 and 14.35.

The walk of a text retypes the output of its handle at the left lift of the output letters (`rtR` after
`tdHoutLR`). Retyping keeps the untyped selected words (`den_rtR`) and keeps four terms keyed jointly at the left lift
of their letters (`par4_rtR`), so the conditions at the leaves give the output letters (`letters_rtR_leafObl4`,
`letters_outOL_leafObl4R`) and the outputs keyed jointly (`par4_leafObl4R`) for the retyped handle as well, and the
walk has its facts at four tuples (`termWalkPar4_leafObl4R`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (NoDupRef)
open PlanarCounting.Statement (ExactFieldPresentation)

section LeafObl

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} [RT.PrincipalReaders] {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (loT : Letter → Fin RT.letters) {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {readers : Fin R₀.letters → ℕ} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act readers hreaders τ)
  (st : ℕ × ℕ → H × Fin R₀.letters) (tw : ℕ → H) (P : DecoProgram)
  (Γ : Subgroup (RT.Perms ⋊[actHom hτ.act hτ.mul] H)) {q : ℕ} (hq : RT.slotWidth ≤ q)
  {op : Fin q → Fin q → Fin q → Fin q} (hop : TwistOperation (RT.sortFrame hq Finset.univ) op)
  (pv : Fin 4 → ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (D₀ : Fin 4 → DecoReading R₀)
  (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
  (κ : ℕ → H) (hun : ∀ x, RT.readerCount x = readers (untyped x))
  (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x))
  (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
  (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹) (hunlo : ∀ l a, untyped (T.lo l a) = a)
  (hpos : ∀ a, 0 < readers a) (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y))
  (hκ : ∀ i u, TypesNode T lo st tw P i u → TypesNode T lo st tw P i (κ i))
  (hΓ : ∀ j h, pv j h ∈ Γ) (hpvr : ∀ j h, (pv j h).right = tw h)
  (hpv4 : ∀ h, Comm4 hτ hq hop fun j => pv j h) (hinj : Function.Injective (RT.sortFrame hq Finset.univ).label)
  (hS : T.ActsOnSorts readers hreaders act)

local notation "PT" => typedDecoProgram T lo tl P
set_option quotPrecheck false in
local notation "DT" j => tdReading (D₀ j) loT untyped hcount (fun h => (pv j h).left) P act κ
set_option quotPrecheck false in
local notation "AL4" j => liftSelTyped T readers hreaders untyped hun act PT (DT j) hunlo hS
  (refCons_typed T untyped lo tl P (DT j) hmate hdual (tdReading_lo_typed lo tl loT P untyped hcount κ (D₀ j)
    (fun h => (pv j h).left) hlo) hunlo)

variable {laws : RT.Laws}
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (I : T.CouponImage mat) (lo₀ : Letter → Fin R₀.letters)
  (table₀ : ℕ → (u v : Word) → Option (OExpr R₀.signature (u.map lo₀) (v.map lo₀))) (ws : WordProgram)
  (couponOut : Fin RT.signature.coupons → RT.Perms → SelWord RT → SelWord RT) (cl : ℕ → Fin RT.letters)
  (tr : Letter → ℕ → ℕ) (trLabel : ℕ) {d : ℕ} (hr : ∀ a, RT.readerCount a ≤ d)
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel readers → TSel readers) (code : RT.Perms ↪ Fin d)
  {X : CompressedExpansion R₀.signature} (stripL : ℕ → Bool) (inProgram outP : CExpr R₀.signature → H)
  (hinP : ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
    CExpr.expandVars X ws c = some (E, ps) → inProgram c = wordPerm T.σ E.1)
  (houtP : ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
    CExpr.expandVars X ws c = some (E, ps) → outP c = wordPerm T.σ E.2.1)
  (hleafU : ∀ c : CExpr R₀.signature, IsLeafC c → (∀ k, c ≠ .occ k) → ∀ {E : Σ u v, OExpr R₀.signature u v}
    {qs : List ℕ}, CExpr.expandVars X ws c = some (E, qs) → wordPerm T.σ E.1 = wordPerm T.σ E.2.1)

set_option quotPrecheck false in
local notation "HC" j => refCons_typed T untyped lo tl P (DT j) hmate hdual
  (tdReading_lo_typed lo tl loT P untyped hcount κ (D₀ j) (fun h => (pv j h).left) hlo) hunlo

include hτ in
/-- **The retyped output of the handle at a leaf where the conditions hold has the output letters** of the expansion,
on an input of the input letters (`LeafObl4.letters`, `den_rtR`). -/
theorem letters_rtR_leafObl4 (Or Ir : Fin 4 → ℕ → DecoSel RT RT.Perms)
    (hrtD : ∀ (w : Fin 4) (l : H) (σ : DecoSel RT RT.Perms), NoDupRef σ →
      untypeSel readers untyped hun (DecoSel.den PT (DT w) (retypeRef T readers hreaders untyped hun act PT (DT w) lo P
        l σ)) = untypeSel readers untyped hun (DecoSel.den PT (DT w) σ))
    (s : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars X ws s = some (E, ps)) (y : Fin 4 → List (Fin d)) (off : ℕ) (ρ : H)
    (h : LeafObl4 lo tl loT hτ st tw P Γ hq hop pv D₀ untyped hcount κ hun hlo hdual hmate hunlo hS I lo₀ table₀ ws
      couponOut cl tr trLabel hr couponOutL code stripL outP (X := X) (laws := laws) Or Ir ρ s y off)
    (w : Fin 4) (σ : (AL4 w).Sel) (hσ : ((AL4 w).den σ).map Sigma.fst = E.1) :
    ((AL4 w).den (rtR T readers hreaders untyped hun act PT (DT w) hunlo hS (HC w) lo P ρ
      (tdHoutLR T readers hreaders untyped hun act PT (DT w) hunlo hS (HC w) I lo₀ table₀ ws couponOut cl tr trLabel
        hr couponOutL code lo P (laws := laws) stripL (Or w) (Ir w) s (y w) off ρ σ))).map Sigma.fst = E.2.1 := by
  rw [den_rtR T readers hreaders untyped hun act PT (DT w) hunlo hS (HC w) lo P (act_one_of hτ.act hτ.mul) (hrtD w)]
  exact h.letters hE w σ hσ

include hun hpos hlo hdual hsd hmate hκ hΓ hpvr hpv4 hinj hunlo hinP houtP hleafU in
/-- **The retyped outputs of the handle at a leaf where the conditions hold are keyed jointly** (`par4_leafObl4`,
then `par4_rtR` at the left lift of the output letters), when the inputs have the letters of the input word and are
keyed jointly at its left lift. -/
theorem par4_leafObl4R (Or Ir : Fin 4 → ℕ → DecoSel RT RT.Perms) (hO : ∀ w off, NoDupRef (Or w off))
    (couponLetters : ∀ ρ k g (tu : TSel readers), tu.letters = R₀.signature.input k →
      (couponOutL ρ k g tu).letters = R₀.signature.output k)
    (hcl : ∀ (Y : Word) (N : ℕ), T.σ (untyped (cl (trW tr Y N))) = 1)
    (hcU : ∀ k g (su : SelWord RT), su.letters.map untyped = (RT.signature.input k).map untyped →
      (couponOut k g su).letters.map untyped = (RT.signature.output k).map untyped)
    (hc_l : ∀ k g g' (su su' : SelWord RT), su.letters = su'.letters →
      su.letters.map untyped = (RT.signature.input k).map untyped →
        (couponOut k g su).letters = (couponOut k g' su').letters)
    (hrtD : ∀ (w : Fin 4) (l : H) (σ : DecoSel RT RT.Perms), NoDupRef σ →
      untypeSel readers untyped hun (DecoSel.den PT (DT w) (retypeRef T readers hreaders untyped hun act PT (DT w) lo P
        l σ)) = untypeSel readers untyped hun (DecoSel.den PT (DT w) σ))
    (s : CExpr R₀.signature) (hs : IsLeafC s) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars X ws s = some (E, ps)) (y : Fin 4 → List (Fin d)) (off : ℕ) (ρ : H)
    (h : LeafObl4 lo tl loT hτ st tw P Γ hq hop pv D₀ untyped hcount κ hun hlo hdual hmate hunlo hS I lo₀ table₀ ws
      couponOut cl tr trLabel hr couponOutL code stripL outP (X := X) (laws := laws) Or Ir ρ s y off)
    (σ : (w : Fin 4) → (AL4 w).Sel) (hσ : ∀ w, ((AL4 w).den (σ w)).map Sigma.fst = E.1)
    (hP : Par4 lo tl loT hτ st tw P Γ hq hop pv D₀ untyped hcount κ (permLift (inProgram s) ρ)
      (fun w => pruneSel PT (σ w).1)) :
    Par4 lo tl loT hτ st tw P Γ hq hop pv D₀ untyped hcount κ (permLift (outP s) ρ)
      (fun w => pruneSel PT (rtR T readers hreaders untyped hun act PT (DT w) hunlo hS (HC w) lo P ρ
        (tdHoutLR T readers hreaders untyped hun act PT (DT w) hunlo hS (HC w) I lo₀ table₀ ws couponOut cl tr trLabel
          hr couponOutL code lo P (laws := laws) stripL (Or w) (Ir w) s (y w) off ρ (σ w))).1) := by
  have h₁ := par4_leafObl4 (hO := hO) (couponLetters := couponLetters) (hcl := hcl) (hcU := hcU) (hc_l := hc_l)
    (hrtD := hrtD) (s := s) (hs := hs) (hE := hE) (y := y) (off := off) (ρ := ρ) (h := h) (σ := σ) (hσ := hσ)
    (hP := hP) (hun := hun) (hpos := hpos) (hlo := hlo) (hdual := hdual) (hsd := hsd) (hmate := hmate) (hκ := hκ)
    (hΓ := hΓ) (hpvr := hpvr) (hpv4 := hpv4) (hinj := hinj) (hunlo := hunlo) (hinP := hinP) (houtP := houtP)
    (hleafU := hleafU) ..
  have hl : permLift (outP s) ρ = leftLift T.σ E.2.1 ρ := by
    rw [houtP s hE]
    rfl
  rw [hl] at h₁ ⊢
  exact par4_rtR (hrtD := hrtD) (ρ := ρ)
    (σ := fun w => tdHoutLR T readers hreaders untyped hun act PT (DT w) hunlo hS (HC w) I lo₀ table₀ ws couponOut cl
      tr trLabel hr couponOutL code lo P (laws := laws) stripL (Or w) (Ir w) s (y w) off ρ (σ w))
    (hσ := fun w => h.letters hE w (σ w) (hσ w)) (hP := h₁) (hmate := hmate) (hdual := hdual) (hlo := hlo)
    (hunlo := hunlo) (hS := hS) (hun := hun) (hτ := hτ) ..

include hτ in
/-- **The output selected words of the walk with the retyped handle follow the letters of the expansions where the
invariant generated by the conditions at the leaves holds** (`letters_outOL_walkJ` at `letters_rtR_leafObl4`), for
the typed terms with any move of the terms (`typedSelAlg`). -/
theorem letters_outOL_leafObl4R (Or Ir : Fin 4 → ℕ → DecoSel RT RT.Perms) (code' : RT.Perms ↪ Fin d)
    (act' : H → RT.Perms → RT.Perms) (inP' : CExpr R₀.signature → H)
    (mvT : Fin 4 → RT.Perms → H → DecoSel RT RT.Perms → DecoSel RT RT.Perms)
    (hnd : ∀ w g l τ, NoDupRef τ → NoDupRef (mvT w g l τ))
    (hden : ∀ w g l τ, NoDupRef τ → untypeSel readers untyped hun (DecoSel.den PT (DT w) (mvT w g l τ)) =
      T.moveSel readers hreaders g l (untypeSel readers untyped hun (DecoSel.den PT (DT w) τ)))
    (hrtD : ∀ (w : Fin 4) (l : H) (σ : DecoSel RT RT.Perms), NoDupRef σ →
      untypeSel readers untyped hun (DecoSel.den PT (DT w) (retypeRef T readers hreaders untyped hun act PT (DT w) lo P
        l σ)) = untypeSel readers untyped hun (DecoSel.den PT (DT w) σ)) :
    ∀ (s : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws s = some (E, ps) → ∀ (y : Fin 4 → List (Fin d)) (off : ℕ) (ρ : H),
      walkJ outP (fun ρ s y off => LeafObl4 lo tl loT hτ st tw P Γ hq hop pv D₀ untyped hcount κ hun hlo hdual hmate
        hunlo hS I lo₀ table₀ ws couponOut cl tr trLabel hr couponOutL code stripL outP (X := X) (laws := laws) Or Ir
        ρ s y off) ρ s y off →
      ∀ (w : Fin 4) (τ' : (typedSelAlg T readers hreaders untyped hun PT (DT w) hunlo (mvT w) (hnd w) (hden w)).Sel),
        ((typedSelAlg T readers hreaders untyped hun PT (DT w) hunlo (mvT w) (hnd w) (hden w)).den τ').map
          Sigma.fst = E.1 →
        ((typedSelAlg T readers hreaders untyped hun PT (DT w) hunlo (mvT w) (hnd w) (hden w)).den
          (outOL code' act' inP' outP ws (typedSelAlg T readers hreaders untyped hun PT (DT w) hunlo (mvT w) (hnd w)
            (hden w))
          (fun s y off ρ σ => rtR T readers hreaders untyped hun act PT (DT w) hunlo hS (HC w) lo P ρ
            (tdHoutLR T readers hreaders untyped hun act PT (DT w) hunlo hS (HC w) I lo₀ table₀ ws couponOut cl tr
              trLabel hr couponOutL code lo P (laws := laws) stripL (Or w) (Ir w) s y off ρ σ))
          s (y w) off ρ τ')).map Sigma.fst = E.2.1 :=
  letters_outOL_walkJ code' act' inP' outP ws _
    (fun w => typedSelAlg T readers hreaders untyped hun PT (DT w) hunlo (mvT w) (hnd w) (hden w))
    (fun w s y off ρ σ => rtR T readers hreaders untyped hun act PT (DT w) hunlo hS (HC w) lo P ρ
      (tdHoutLR T readers hreaders untyped hun act PT (DT w) hunlo hS (HC w) I lo₀ table₀ ws couponOut cl tr trLabel
        hr couponOutL code lo P (laws := laws) stripL (Or w) (Ir w) s y off ρ σ))
    (fun g l tw => LiftedLetters.letters_moveSel T readers hreaders g l tw)
    (fun s _ _ _ hE y off ρ h w τ' hτ' =>
      letters_rtR_leafObl4 (hτ := hτ) (Or := Or) (Ir := Ir) (hrtD := hrtD) (s := s) (hE := hE) (y := y) (off := off)
        (ρ := ρ) (h := h) (w := w) (σ := τ') (hσ := hτ') ..)

end LeafObl

section Walk4

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} [RT.PrincipalReaders] {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (loT : Letter → Fin RT.letters) {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {readers : Fin R₀.letters → ℕ} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act readers hreaders τ)
  (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
  (hun : ∀ x, RT.readerCount x = readers (untyped x)) {Context : Type} {q : ℕ}
  (arity : Context → ℕ) (st : Context → ℕ × ℕ → H × Fin R₀.letters) (tw : Context → ℕ → H)
  (P : Context → DecoProgram) (Γ : Context → Subgroup (RT.Perms ⋊[actHom hτ.act hτ.mul] H)) (hq : RT.slotWidth ≤ q)
  {op : Fin q → Fin q → Fin q → Fin q} (hop : TwistOperation (RT.sortFrame hq Finset.univ) op)
  (pv : (x : Context) → (Fin (arity x) → Fin q) → ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H)
  (D₀ : (x : Context) → (Fin (arity x) → Fin q) → DecoReading R₀) (κ : Context → ℕ → H)
  (hlo : ∀ y l, loT (tl y l) = T.lo l (lo y))
  (hdual : ∀ y l, tl (dualLetter y) (T.σ (lo y) * l) = dualLetter (tl y l))
  (hmate : ∀ y, T.σ (lo (dualLetter y)) = (T.σ (lo y))⁻¹) (hunlo : ∀ l a, untyped (T.lo l a) = a)
  (hpos : ∀ a, 0 < readers a) (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y))
  (hκ : ∀ x i u, TypesNode T lo (st x) (tw x) (P x) i u → TypesNode T lo (st x) (tw x) (P x) i (κ x i))
  (hinj : Function.Injective (RT.sortFrame hq Finset.univ).label) (hS : T.ActsOnSorts readers hreaders act)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (inProgram outP : Context → CExpr R₀.signature → H)
  {X : Context → CompressedExpansion R₀.signature} (ws : Context → WordProgram)
  (hinP : ∀ x (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
    CExpr.expandVars (X x) (ws x) c = some (E, ps) → inProgram x c = wordPerm T.σ E.1)
  (houtP : ∀ x (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
    CExpr.expandVars (X x) (ws x) c = some (E, ps) → outP x c = wordPerm T.σ E.2.1)
  (hleafU : ∀ x (c : CExpr R₀.signature), IsLeafC c → (∀ k, c ≠ .occ k) →
    ∀ {E : Σ u v, OExpr R₀.signature u v} {qs : List ℕ}, CExpr.expandVars (X x) (ws x) c = some (E, qs) →
      wordPerm T.σ E.1 = wordPerm T.σ E.2.1)
  {laws : RT.Laws}
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (I : T.CouponImage mat) (lo₀ : Letter → Fin R₀.letters)
  (table₀ : ℕ → (u v : Word) → Option (OExpr R₀.signature (u.map lo₀) (v.map lo₀)))
  (couponOut : Fin RT.signature.coupons → RT.Perms → SelWord RT → SelWord RT) (cl : ℕ → Fin RT.letters)
  (tr : Letter → ℕ → ℕ) (trLabel : ℕ) (hr : ∀ a, RT.readerCount a ≤ d)
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel readers → TSel readers) (stripL : ℕ → Bool)

set_option quotPrecheck false in
/-- The typed program of a context. -/
local notation "PTX" x:max => typedDecoProgram T lo tl (P x)

set_option quotPrecheck false in
/-- The typed reading of a tuple. -/
local notation "DX" x:max z:max => tdReading (D₀ x z) loT untyped hcount (fun h => (pv x z h).left) (P x) act (κ x)

set_option quotPrecheck false in
/-- The references of the typed reading of a tuple have the typed words of their untyped words. -/
local notation "HCX" x:max z:max => refCons_typed T untyped lo tl (P x) (DX x z) hmate hdual
  (tdReading_lo_typed lo tl loT (P x) untyped hcount (κ x) (D₀ x z) (fun h => (pv x z h).left) hlo) hunlo

set_option hygiene false in
/-- The typed terms with the moves `mvT`. -/
local notation "AT" => fun x' => par4SelAlgTyped lo tl loT hτ (st x') (tw x') (P x') (Γ x') hq hop (pv x') (D₀ x')
  untyped hcount (κ x') hun hunlo (mvT x') (hnd x') (hden x') (hmv4 x')

include hpos hsd hκ hinj hinP houtP hleafU in
/-- **The facts of the walk at four tuples from the conditions at the leaves, for the handle retyped at its output**
(for Lemma 12.4): as `termWalkPar4_leafObl4`, the output of the handle
at the lifts of the nodes retyped at the left lift of its letters (`rtR`), by `letters_outOL_leafObl4R` and
`par4_leafObl4R`. -/
theorem termWalkPar4_leafObl4R
    (mvT : (x : Context) → (Fin (arity x) → Fin q) → RT.Perms → H → DecoSel RT RT.Perms → DecoSel RT RT.Perms)
    (hnd : ∀ x z g l τ', NoDupRef τ' → NoDupRef (mvT x z g l τ'))
    (hden : ∀ x z g l τ', NoDupRef τ' → untypeSel readers untyped hun (DecoSel.den (PTX x) (DX x z) (mvT x z g l τ')) =
      T.moveSel readers hreaders g l (untypeSel readers untyped hun (DecoSel.den (PTX x) (DX x z) τ')))
    (hmv4 : ∀ x (zs' : Fin 4 → Fin (arity x) → Fin q) (g : Fin 4 → RT.Perms) (μ l : H)
      (σ : Fin 4 → DecoSel RT RT.Perms), (∀ w, NoDupRef (σ w)) →
      Par4 lo tl loT hτ (st x) (tw x) (P x) (Γ x) hq hop (fun w => pv x (zs' w)) (fun w => D₀ x (zs' w)) untyped
        hcount (κ x) μ (fun w => pruneSel (PTX x) (σ w)) →
      (∀ w, (⟨g w, l⁻¹ * μ⟩ : RT.Perms ⋊[actHom hτ.act hτ.mul] H) ∈ Γ x) →
      Comm4 hτ hq hop (fun w => (⟨g w, l⁻¹ * μ⟩ : RT.Perms ⋊[actHom hτ.act hτ.mul] H)) →
      Par4 lo tl loT hτ (st x) (tw x) (P x) (Γ x) hq hop (fun w => pv x (zs' w)) (fun w => D₀ x (zs' w)) untyped
        hcount (κ x) l (fun w => pruneSel (PTX x) (mvT x (zs' w) (g w) l (σ w))))
    (x : Context) (zs : Fin 4 → Fin (arity x) → Fin q) (Or Ir : (Fin (arity x) → Fin q) → ℕ → DecoSel RT RT.Perms)
    (hO : ∀ z off, NoDupRef (Or z off))
    (couponLetters : ∀ ρ k g (tu : TSel readers), tu.letters = R₀.signature.input k →
      (couponOutL ρ k g tu).letters = R₀.signature.output k)
    (hcl : ∀ (Y : Word) (N : ℕ), T.σ (untyped (cl (trW tr Y N))) = 1)
    (hcU : ∀ k g (su : SelWord RT), su.letters.map untyped = (RT.signature.input k).map untyped →
      (couponOut k g su).letters.map untyped = (RT.signature.output k).map untyped)
    (hc_l : ∀ k g g' (su su' : SelWord RT), su.letters = su'.letters →
      su.letters.map untyped = (RT.signature.input k).map untyped →
        (couponOut k g su).letters = (couponOut k g' su').letters)
    (hrtD : ∀ (w : Fin 4) (l : H) (σ : DecoSel RT RT.Perms), NoDupRef σ →
      untypeSel readers untyped hun (DecoSel.den (PTX x) (DX x (zs w)) (retypeRef T readers hreaders untyped hun act
        (PTX x) (DX x (zs w)) lo (P x) l σ)) = untypeSel readers untyped hun (DecoSel.den (PTX x) (DX x (zs w)) σ))
    (v₀ : RowVisit R₀.signature H (Fin (arity x) → Fin q) (fun z => (((AT) x).A z).Sel) d)
    (hΓ : ∀ w h, pv x (zs w) h ∈ Γ x) (hpvr : ∀ w h, (pv x (zs w) h).right = tw x h)
    (hpv4 : ∀ h, Comm4 hτ hq hop fun w => pv x (zs w) h)
    (hE₀ : ∃ E ps, CExpr.expandVars (X x) (ws x) v₀.node = some (E, ps))
    (hJ₀ : walkJ (outP x) (fun ρ s y off => LeafObl4 lo tl loT hτ (st x) (tw x) (P x) (Γ x) hq hop
      (fun w => pv x (zs w)) (fun w => D₀ x (zs w)) untyped hcount (κ x) hun hlo hdual hmate hunlo hS I lo₀ table₀
      (ws x) couponOut cl tr trLabel hr couponOutL code stripL (outP x) (X := X x) (laws := laws)
      (fun w => Or (zs w)) (fun w => Ir (zs w)) ρ s y off) v₀.ρ v₀.node (fun w => v₀.y (zs w)) v₀.off)
    (hO₀ : OccPairs4 hτ (Γ x) hq hop code (inProgram x) (outP x) v₀.node (fun w => v₀.y (zs w)) v₀.ρ)
    (hσ₀ : ∀ w, (v₀.σ (zs w)).1 = .lit []) :
    TermWalkPar4 lo tl loT hτ untyped hcount hun arity st tw P Γ hq hop pv D₀ κ code inProgram outP (X := X) ws (AT) x zs
      (fun z s y off ρ σ => rtR T readers hreaders untyped hun act (PTX x) (DX x z) hunlo hS (HCX x z) lo (P x) ρ
        (tdHoutLR T readers hreaders untyped hun act (PTX x) (DX x z) hunlo hS (HCX x z) I lo₀ table₀ (ws x) couponOut
          cl tr trLabel hr couponOutL code lo (P x) (laws := laws) stripL (Or z) (Ir z) s y off ρ σ))
      (walkJ (outP x) (fun ρ s y off => LeafObl4 lo tl loT hτ (st x) (tw x) (P x) (Γ x) hq hop
        (fun w => pv x (zs w)) (fun w => D₀ x (zs w)) untyped hcount (κ x) hun hlo hdual hmate hunlo hS I lo₀ table₀
        (ws x) couponOut cl tr trLabel hr couponOutL code stripL (outP x) (X := X x) (laws := laws)
        (fun w => Or (zs w)) (fun w => Ir (zs w)) ρ s y off)) v₀ where
  hΓ := hΓ
  hpvr := hpvr
  hpv4 := hpv4
  hJc ρ f g y off h := walkJ_comp (outP x) _ ρ f g y off h
  hJt ρ f g y off h := walkJ_tensor (outP x) _ ρ f g y off h
  hletW s _ _ hE y off ρ σ w hJ hσ :=
    letters_outOL_leafObl4R lo tl loT hτ (st x) (tw x) (P x) (Γ x) hq hop (fun w => pv x (zs w))
      (fun w => D₀ x (zs w)) untyped hcount (κ x) hun hlo hdual hmate hunlo hS I lo₀ table₀ (ws x) couponOut cl tr
      trLabel hr couponOutL code stripL (outP x) (X := X x) (laws := laws) (fun w => Or (zs w)) (fun w => Ir (zs w))
      code act (inProgram x) (fun w => mvT x (zs w)) (fun w => hnd x (zs w)) (fun w => hden x (zs w)) hrtD s hE y off ρ hJ
      w (σ w) hσ
  hleaf4 s hs _ _ hE y off ρ σ hJ hσ hP := by
    rw [walkJ_leaf (outP x) _ hs] at hJ
    exact par4_leafObl4R (lo := lo) (tl := tl) (loT := loT) (hτ := hτ) (st := st x) (tw := tw x) (P := P x)
      (Γ := Γ x) (hq := hq) (hop := hop) (pv := fun w => pv x (zs w)) (D₀ := fun w => D₀ x (zs w))
      (untyped := untyped) (hcount := hcount) (κ := κ x) (hun := hun) (hlo := hlo) (hdual := hdual) (hmate := hmate)
      (hunlo := hunlo) (hpos := hpos) (hsd := hsd) (hκ := hκ x) (hΓ := hΓ) (hpvr := hpvr) (hpv4 := hpv4)
      (hinj := hinj) (hS := hS) (I := I) (lo₀ := lo₀) (table₀ := table₀) (ws := ws x) (couponOut := couponOut)
      (cl := cl) (tr := tr) (trLabel := trLabel) (hr := hr) (couponOutL := couponOutL) (code := code) (X := X x)
      (stripL := stripL) (inProgram := inProgram x) (outP := outP x) (hinP := hinP x) (houtP := houtP x) (hleafU := hleafU x)
      (laws := laws) (Or := fun w => Or (zs w)) (Ir := fun w => Ir (zs w)) (hO := fun w => hO (zs w))
      (couponLetters := couponLetters) (hcl := hcl) (hcU := hcU) (hc_l := hc_l) (hrtD := hrtD) (s := s) (hs := hs)
      (hE := hE) (y := y) (off := off) (ρ := ρ) (h := hJ) (σ := σ) (hσ := hσ) (hP := hP)
  hE₀ := hE₀
  hJ₀ := hJ₀
  hO₀ := hO₀
  hσ₀ := hσ₀

end Walk4

end SymPlGH.Record.Direct
