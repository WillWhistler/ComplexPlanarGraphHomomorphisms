module

public import SymPlGH.Even.Direct.Route.RouteLeafWalk
public import SymPlGH.Even.Direct.Route.RouteIslandText
public import SymPlGH.Even.Direct.Route.RouteHoutBlocks

/-!
# The conditions of the walk of the route outside and inside the island cores

See Lemmas 14.36 and 14.37, read in the labelled frame of Lemma 13.25.

The laws of the walk at the typed datum pass to stronger conditions (`TDWalkLaws.mono`). Outside the island cores no
table node carries a core label (`CExpr.CoreTablesIn`), so a condition at every node holds outside the island cores
together with the absence of strip coupons, and at every node of the island cores alone (`nodesFitB_noStrip`). On a
typed input the handle at the lifts of the nodes is the output handle `tdHoutL` at every node other than a strip coupon
(`tdHoutLR_of_notStale`, from the absence of stale tokens).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Mono

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} {readers : Fin R₀.letters → ℕ}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a}
  {un : Fin RT.letters → Fin R₀.letters} {hun : ∀ x, RT.readerCount x = readers (un x)}
  {act : H → RT.Perms → RT.Perms} {PT : DecoProgram} {DT : DecoReading RT} {hunlo : ∀ l a, un (T.lo l a) = a}
  {hS : T.ActsOnSorts readers hreaders act}
  {hcons : ∀ (a : ℕ) (m : RT.Perms) (b : Bool), SelWord.letters (DecoSel.den PT DT (.ref a m b)) =
    T.word ((SelWord.letters (DecoSel.den PT DT (.ref a m b))).map un) (refLift T un PT DT a b)}
  {lo : Letter → Fin R₀.letters} {P : DecoProgram}
  {hrtD : ∀ (l : H) (σ : DecoSel RT RT.Perms), EvenProg.NoDupRef σ →
    untypeSel readers un hun (DecoSel.den PT DT (retypeRef T readers hreaders un hun act PT DT lo P l σ)) =
      untypeSel readers un hun (DecoSel.den PT DT σ)}

local notation "AR" => liftSelRelift T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD

variable {S : CouponSignature R₀.letters} {d : ℕ} {X : CompressedExpansion S} {ws : WordProgram}
  {inProgram outP : CExpr S → H}

/-- **The laws of the walk pass to stronger conditions.** -/
theorem TDWalkLaws.mono {HoutL : CExpr S → List (Fin d) → ℕ → H → (AR).Sel → (AR).Sel}
    {Qt Qo Qt' Qo' : CExpr S → List (Fin d) → ℕ → H → Prop}
    (W : TDWalkLaws T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws inProgram outP HoutL Qt Qo)
    (ht : ∀ s y off ρ, Qt' s y off ρ → Qt s y off ρ) (ho : ∀ s y off ρ, Qo' s y off ρ → Qo s y off ρ) :
    TDWalkLaws T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws inProgram outP HoutL Qt' Qo' where
  expands := fun s y off ρ h => W.expands s y off ρ (ht s y off ρ h)
  inP_eq := W.inP_eq
  outP_eq := W.outP_eq
  leafLetT := fun s hs _ _ hE y off ρ τ h hτ => W.leafLetT s hs hE y off ρ τ (ht s y off ρ h) hτ
  expandsO := fun s y off ρ h => W.expandsO s y off ρ (ho s y off ρ h)
  leafLet := fun s hs _ _ hE y off ρ τ h hτ => W.leafLet s hs hE y off ρ τ (ho s y off ρ h) hτ

end Mono

section Fit

variable {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {d : ℕ} (outP : CExpr S → H)
  (island : CExpr S → Bool) {coreL stripL : ℕ → Bool} (trLabel : ℕ)

/-- **A condition at every node holds outside the island cores with the absence of strip coupons**, and at every
node of the island cores, when the tables of core labels lie inside the island cores and the strip labels are core
labels. -/
theorem nodesFitB_noStrip (hsc : ∀ l, stripL l = true → coreL l = true)
    {Q : CExpr S → List (Fin d) → ℕ → H → Prop} :
    ∀ (c : CExpr S) (y : List (Fin d)) (off : ℕ) (ρ : H), CExpr.CoreTablesIn coreL island c →
      NodesFit outP Q c y off ρ →
      NodesFitB outP island (fun s y off ρ => Q s y off ρ ∧ isStripT stripL trLabel s = false) Q c y off ρ
  | .comp f g, y, off, ρ, hc, h => by
      refine ⟨⟨h.1, rfl⟩, fun _ => h, fun hi => ⟨?_, ?_⟩⟩
      · exact nodesFitB_noStrip hsc f _ _ _ (hc.comp_left hi) h.2.1
      · exact nodesFitB_noStrip hsc g _ _ _ (hc.comp_right hi) h.2.2
  | .tensor f g, y, off, ρ, hc, h =>
      ⟨⟨h.1, rfl⟩, nodesFitB_noStrip hsc f _ _ _ hc.tensor_left h.2.1,
        nodesFitB_noStrip hsc g _ _ _ hc.tensor_right h.2.2⟩
  | .table l a b, _, _, _, hc, h => by
      refine ⟨h, ?_⟩
      have hl : stripL l = false := by
        cases hs : stripL l
        · rfl
        · exact absurd (hsc l hs) (by rw [hc.table]; decide)
      simp [isStripT, hl]
  | .occ _, _, _, _, _, h => ⟨h, rfl⟩
  | .read _, _, _, _, _, h => ⟨h, rfl⟩
  | .select _, _, _, _, _, h => ⟨h, rfl⟩
  | .identity _, _, _, _, _, h => ⟨h, rfl⟩
  | .cup _, _, _, _, _, h => ⟨h, rfl⟩
  | .cap _, _, _, _, _, h => ⟨h, rfl⟩

end Fit

section Handle

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {laws : RT.Laws} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a)
  (un : Fin RT.letters → Fin R₀.letters) (hun : ∀ x, RT.readerCount x = readers (un x))
  (act : H → RT.Perms → RT.Perms) (PT : DecoProgram) (DT : DecoReading RT) (hunlo : ∀ l a, un (T.lo l a) = a)
  (hS : T.ActsOnSorts readers hreaders act)
  (hcons : ∀ (a : ℕ) (m : RT.Perms) (b : Bool), SelWord.letters (DecoSel.den PT DT (.ref a m b)) =
    T.word ((SelWord.letters (DecoSel.den PT DT (.ref a m b))).map un) (refLift T un PT DT a b))
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (I : T.CouponImage mat) (lo₀ : Letter → Fin R₀.letters)
  (table₀ : ℕ → (u v : Word) → Option (OExpr R₀.signature (u.map lo₀) (v.map lo₀)))
  (ws : WordProgram) (couponOut : Fin RT.signature.coupons → RT.Perms → SelWord RT → SelWord RT)
  (cl : ℕ → Fin RT.letters) (tr : Letter → ℕ → ℕ) (trLabel : ℕ) {d : ℕ} (hr : ∀ a, RT.readerCount a ≤ d)
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel readers → TSel readers) (code : RT.Perms ↪ Fin d)
  (lo : Letter → Fin R₀.letters) (P : DecoProgram)
  (hrtD : ∀ (l : H) (σ : DecoSel RT RT.Perms), EvenProg.NoDupRef σ →
    untypeSel readers un hun (DecoSel.den PT DT (retypeRef T readers hreaders un hun act PT DT lo P l σ)) =
      untypeSel readers un hun (DecoSel.den PT DT σ))

local notation "AL" => liftSelTyped T readers hreaders un hun act PT DT hunlo hS hcons
local notation "AR" => liftSelRelift T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD

/-- **Without stale tokens the handle at the lifts of the nodes is the output handle `tdHoutL`** at every node other
than a strip coupon. -/
theorem tdHoutLR_of_notStale (stripL : ℕ → Bool) (Or Ir : ℕ → DecoSel RT RT.Perms) {s : CExpr R₀.signature}
    (hst : isStripT stripL trLabel s = false) (y : List (Fin d)) (off : ℕ) (ρ : H) (τ : (AL).Sel)
    (hn : staleRef T readers hreaders un hun PT DT lo P (leftLift T.σ (TSel.letters ((AL).den τ)) ρ) τ.1 = false) :
    tdHoutLR laws T readers hreaders un hun act PT DT hunlo hS hcons I lo₀ table₀ ws couponOut cl tr trLabel hr
        couponOutL code lo P stripL Or Ir s y off ρ τ =
      tdHoutL (laws := laws) T readers hreaders un hun act PT DT hunlo hS hcons I lo₀ table₀ ws couponOut cl tr
        trLabel hr couponOutL code Or Ir s y off ρ τ := by
  unfold tdHoutLR rtR
  simp only [hn, Bool.false_eq_true, ↓reduceIte]
  exact tdHoutLS_of_not T readers hreaders un hun act PT DT hunlo hS hcons I lo₀ table₀ ws couponOut cl tr trLabel hr
    (laws := laws) couponOutL code stripL Or Ir hst y off ρ τ

variable (X : CompressedExpansion R₀.signature) (inProgram outP : CExpr R₀.signature → H)
  (carries : Fin R₀.signature.coupons → Bool) (isIslandC : CExpr R₀.signature → Bool)

/-- **At a node where the condition of the walk holds the handle at the lifts of the nodes is the output handle
`tdHoutL` on the moved input** (the hypothesis `hHoutB` of the program of the walk at the blocks; Lemma 13.25): the
condition at the node excludes the strip coupons and expands the node, and the input moved in the relifting algebra is
retyped from the left lift of the input word, so it has no stale token there (`staleRef_retypeRef_self`). -/
theorem tdHoutLR_eq_of_tdWalkC (stripL : ℕ → Bool) (Or Ir : ℕ → DecoSel RT RT.Perms)
    {Qt Qb Qo : CExpr R₀.signature → List (Fin d) → ℕ → H → Prop}
    (hQt : ∀ s y off ρ, Qt s y off ρ → isStripT stripL trLabel s = false ∧
      ∃ (E : Σ u v, OExpr R₀.signature u v) (ps : List ℕ), CExpr.expandVars X ws s = some (E, ps))
    (hinP : ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → inProgram c = wordPerm T.σ E.1) :
    ∀ (s : CExpr R₀.signature) (y : List (Fin d)) (off : ℕ) (ρ : H) (g : RT.Perms) (t : H) (σ : (AR).Sel),
      TDWalkC T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws outP carries isIslandC Qt Qb Qo s y
        off ρ g t σ →
      tdHoutLR laws T readers hreaders un hun act PT DT hunlo hS hcons I lo₀ table₀ ws couponOut cl tr trLabel hr
          couponOutL code lo P stripL Or Ir s y off ρ ((AR).move g (permLift (inProgram s) ρ) σ) =
        tdHoutL (laws := laws) T readers hreaders un hun act PT DT hunlo hS hcons I lo₀ table₀ ws couponOut cl tr
          trLabel hr couponOutL code Or Ir s y off ρ ((AR).move g (permLift (inProgram s) ρ) σ) := by
  intro s y off ρ g t σ hC
  obtain ⟨hN, -, hT⟩ := hC
  obtain ⟨hst, E, ps, hE⟩ := hQt s y off ρ (NodesFitB.here outP isIslandC s y off ρ hN)
  have hun' : TSel.letters ((AR).den ((AR).move g (permLift (inProgram s) ρ) σ)) = E.1 :=
    (map_den_move T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD g _ σ).trans (hT hE)
  have hl : leftLift T.σ (TSel.letters ((AR).den ((AR).move g (permLift (inProgram s) ρ) σ))) ρ = permLift (inProgram s) ρ := by
    rw [hun', hinP s hE]
    rfl
  refine tdHoutLR_of_notStale T readers hreaders un hun act PT DT hunlo hS hcons I lo₀ table₀ ws couponOut cl tr
    trLabel hr couponOutL code lo P stripL Or Ir hst y off ρ _ ?_
  show staleRef T readers hreaders un hun PT DT lo P
    (leftLift T.σ (TSel.letters ((AR).den ((AR).move g (permLift (inProgram s) ρ) σ))) ρ)
    (retypeRef T readers hreaders un hun act PT DT lo P (permLift (inProgram s) ρ)
      (moveTyped T readers hreaders un hun act PT DT g (permLift (inProgram s) ρ) σ.1)) = false
  rw [hl]
  exact staleRef_retypeRef_self T readers hreaders un hun act PT DT hunlo lo P hrtD _ _
    (noDupRef_moveTyped T readers hreaders un hun act PT DT g _ σ.1 σ.2)

end Handle

end SymPlGH.Record.Direct
