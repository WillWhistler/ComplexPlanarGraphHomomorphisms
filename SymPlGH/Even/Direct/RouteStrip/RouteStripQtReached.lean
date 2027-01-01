module

public import SymPlGH.Even.Direct.RouteStrip.RouteStripQt
public import SymPlGH.Even.Direct.Route.RouteMirrorExpand

/-!
# A condition at the strip coupons of the reached word subdivisions, and the closed root over the mirrors

See Lemmas 14.36 and 14.37 (the nodes of the text reached from a root), read in the labelled frame of
Lemma 13.25 (the expressions with the mirrors of the coupon types).

* At every visit of the walk with the coupons mapped that a family of visits reaches, whose node is a word subdivision
  `cl ∘ (w₁ ⊗ (U ⊗ w₂))` with a strip coupon `cl`, a condition holding at every node of the text at the mapped root
  holds at the strip coupon, at the offset and the right lift of the visit (`table_of_reached_mapSig`, from
  `table_of_rowVisits_mapSig`): the condition `routeQt` at the strip coupons of the reached word subdivisions.
* A closed text expanded over an expansion of a datum has its map expanded over the expansion of the datum with mirrors
  at the table read there (`expandVars_mirror_mapSig_closed`), and every expansion of the map has the empty input word
  (`expandVars_mirror_mapSig_closed_fst`): the expansion at the mapped root and its input word.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

section Reached

variable {n : ℕ} {S S' : CouponSignature n} (f : Fin S.coupons → Fin S'.coupons)
  {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {H : Type} [Group H]
  {readers : Fin n → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {Z : Type}

/-- **A condition at every node of the text holds at the strip coupons of the reached word subdivisions**
(Lemmas 14.36 and 14.37): from a root of the walk with the coupons mapped whose node is the map of the text `c₀`, at
which a condition `Q z` holds at every node of `c₀` at every tuple `z` of the domain `D`, at the part of the tuple,
the offset and the right lift of the root, when the walk reads the output permutations of the text at the mapped
expressions (`ho`), at every visit of a family `Reach` whose node is a word subdivision with a strip coupon and whose
row is visited from the root (`hRV`), the condition holds at the strip coupon at the offset and the right lift of the
visit. -/
theorem table_of_reached_mapSig (Wk : CoreWalk R S' H d mv Z) (carries : Fin S'.coupons → Bool)
    (island : CExpr S' → Bool) {outP : CExpr S → H} (ho : ∀ g, Wk.outP (CExpr.mapSig f g) = outP g)
    {Q : Z → CExpr S → List (Fin d) → ℕ → H → Prop} {D : Z → Prop}
    {v₀ : RowVisit S' H Z (fun z => (Wk.AL z).Sel) d} {c₀ : CExpr S} (hn₀ : v₀.node = CExpr.mapSig f c₀)
    (hroot : ∀ z, D z → NodesFit outP (Q z) c₀ (v₀.y z) v₀.off v₀.ρ)
    {Reach : CoreVisit.Of Wk × ℕ × ℕ → Prop} (stripL : ℕ → Bool)
    (hRV : ∀ (w : CoreVisit.Of Wk) (tv st' l : ℕ) (a b w₁ : ℕ × Bool) (Cc : CExpr S') (w₂ : ℕ × Bool),
      Reach (w, tv, st') →
      w.row.node = .comp (.table l a b) (.tensor (.identity w₁) (.tensor Cc (.identity w₂))) → stripL l = true →
      RowVisits Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL carries island v₀ w.row) :
    ∀ (w : CoreVisit.Of Wk) (tv st' l : ℕ) (a b w₁ : ℕ × Bool) (Cc : CExpr S') (w₂ : ℕ × Bool),
      Reach (w, tv, st') →
      w.row.node = .comp (.table l a b) (.tensor (.identity w₁) (.tensor Cc (.identity w₂))) → stripL l = true →
      ∀ z, D z → ∃ y, Q z (.table l a b) y w.row.off w.row.ρ := by
  intro w tv st' l a b w₁ Cc w₂ hR hn hs z hz
  exact ⟨_, table_of_rowVisits_mapSig f Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL carries island ho z hn₀
    (hroot z hz) (hRV w tv st' l a b w₁ Cc w₂ hR hn hs) hn⟩

end Reached

section Closed

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} (lo : Letter → Fin R.letters)
  (hdual : ∀ a, lo (dualLetter a) = R.dual (lo a)) (hd : ∀ a, lo (dualLetter a) = R.withMirrors.dual (lo a))
  (rail : Letter → Bool) (table : ℕ → (u v : Word) → Option (OExpr R.signature (u.map lo) (v.map lo)))
  (ws : WordProgram)

/-- **The map of a closed text is expanded over the datum with mirrors at the table read there**, with the same
coordinates of the variables. -/
theorem expandVars_mirror_mapSig_closed {c : CExpr R.signature} {e : OExpr R.signature [] []} {ps : List ℕ}
    (h : CExpr.expandVars (datumExpansionAt lo hdual rail table) ws c = some (⟨[], [], e⟩, ps)) :
    ∃ (E : Σ u v, OExpr R.withMirrors.signature u v) (ps' : List ℕ),
      CExpr.expandVars (datumExpansionAt (R := R.withMirrors) lo hd rail (mirrorTable lo table)) ws
        (CExpr.mapSig R.embedIdx c) = some (E, ps') :=
  ⟨_, _, expandVars_mirror_of_mapSig lo hdual hd rail table table ws (fun _ _ _ _ h => h) _ _
    (CExpr.expandVars_mapSig_closed R.embedIdx R.input_embedIdx R.output_embedIdx _ ws h)⟩

/-- **Every expansion of the map of a closed text over the datum with mirrors has the empty input word.** -/
theorem expandVars_mirror_mapSig_closed_fst {c : CExpr R.signature} {e : OExpr R.signature [] []} {ps : List ℕ}
    (h : CExpr.expandVars (datumExpansionAt lo hdual rail table) ws c = some (⟨[], [], e⟩, ps))
    {E : Σ u v, OExpr R.withMirrors.signature u v} {ps' : List ℕ}
    (hE : CExpr.expandVars (datumExpansionAt (R := R.withMirrors) lo hd rail (mirrorTable lo table)) ws
      (CExpr.mapSig R.embedIdx c) = some (E, ps')) : E.1 = [] := by
  have h' := expandVars_mirror_of_mapSig lo hdual hd rail table table ws (fun _ _ _ _ h => h) _ _
    (CExpr.expandVars_mapSig_closed R.embedIdx R.input_embedIdx R.output_embedIdx _ ws h)
  have e2 := Option.some.inj (hE.symm.trans h')
  exact congrArg (fun r => r.1.1) e2

end Closed

section Lit

variable {n : ℕ} {readers : Fin n → ℕ} {G H : Type}
  {mv : G → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}

/-- The empty selected word has no letters. -/
theorem letters_den_lit_nil (AL : LiftSelAlg n readers G H mv) : TSel.letters (AL.den (AL.lit [])) = [] := by
  rw [AL.den_lit]
  rfl

end Lit

end SymPlGH.Record.Direct
