module

public import SymPlGH.Even.Direct.RouteStrip.RouteStripKeyOrReached
public import SymPlGH.Even.Direct.Core.CoreWalkMapSigWithOf
public import SymPlGH.Even.Direct.Route.RouteKeptCoords
public import SymPlGH.Even.Direct.Route.RouteMirrorTable

/-!
# Facts at the walk of a core with its coupons mapped into the signature with mirrors

See Lemmas 14.34, 14.36 and 14.37, read along the map of the signature into the signature with
mirrors, which keeps the words of the coupons.

The rows reached in the walk with the coupons mapped, from a mapped root, are the mapped rows reached in the walk
(`RowVisits.exists_of_mapSigWith`), so the output selected words of the reached rows have the output letters of their
expansions there when they have them in the walk (`RowVisits.outLetters_mapSigWith`). An expansion at a table holds
alike at every table extending it (`expandVars_datumExpansionAt_of_sub`). A fact of the right lift, the offset, the
label and the two ports at the strip tables of a text holds at the word subdivisions reached in the walk with mirrors
(`wordNodesFit_strip_ports_reached_mirror`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Record.Direct

section Converse

variable {n : ℕ} {S S' : CouponSignature n} {f : Fin S.coupons → Fin S'.coupons}

/-- **A mapped expression that is a composite is the map of a composite.** -/
theorem mapSig_eq_comp_inv {c : CExpr S} {a b : CExpr S'} (h : CExpr.mapSig f c = .comp a b) :
    ∃ a' b', c = .comp a' b' ∧ a = CExpr.mapSig f a' ∧ b = CExpr.mapSig f b' := by
  cases c with
  | comp a' b' => exact ⟨a', b', rfl, (CExpr.comp.inj h).1.symm, (CExpr.comp.inj h).2.symm⟩
  | _ => simp [CExpr.mapSig] at h

/-- **A mapped expression that is a tensor product is the map of a tensor product.** -/
theorem mapSig_eq_tensor_inv {c : CExpr S} {a b : CExpr S'} (h : CExpr.mapSig f c = .tensor a b) :
    ∃ a' b', c = .tensor a' b' ∧ a = CExpr.mapSig f a' ∧ b = CExpr.mapSig f b' := by
  cases c with
  | tensor a' b' => exact ⟨a', b', rfl, (CExpr.tensor.inj h).1.symm, (CExpr.tensor.inj h).2.symm⟩
  | _ => simp [CExpr.mapSig] at h

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {H : Type} [Group H]
  {readers : Fin n → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {N q : ℕ}
  (Wk : CoreWalk R S H d mv (Fin N → Fin q)) (hf : Function.Injective f) (hin : ∀ k, S'.input (f k) = S.input k)
  (hout : ∀ k, S'.output (f k) = S.output k) {i o : CExpr S' → H} (hi : ∀ c, i (CExpr.mapSig f c) = Wk.inProgram c)
  (ho : ∀ c, o (CExpr.mapSig f c) = Wk.outP c)

include hf hin hout hi ho in
/-- **The rows reached in the walk with the coupons mapped from a mapped root are the mapped rows reached in the
walk**, when the tests of the leaves of the walk and the carrying of the coupons are read along the map. -/
theorem RowVisits.exists_of_mapSigWith {carries : Fin S.coupons → Bool} {carries' : Fin S'.coupons → Bool}
    (hc : ∀ k, carries' (f k) = carries k) {island : CExpr S → Bool} {island' : CExpr S' → Bool}
    (hisl : ∀ c, island' (CExpr.mapSig f c) = island c) {v₀ : RowVisit S H (Fin N → Fin q) (fun z => (Wk.AL z).Sel) d}
    {v : RowVisit S' H (Fin N → Fin q) (fun z => ((Wk.mapSigWith f i o).AL z).Sel) d}
    (h : RowVisits (Wk.mapSigWith f i o).code (Wk.mapSigWith f i o).act (Wk.mapSigWith f i o).inProgram
      (Wk.mapSigWith f i o).outP (Wk.mapSigWith f i o).ws (Wk.mapSigWith f i o).AL (Wk.mapSigWith f i o).HoutL
      carries' island' (v₀.mapNode f) v) :
    ∃ v', RowVisits Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL carries island v₀ v' ∧
      v = v'.mapNode f := by
  have hback : ∀ a b : CExpr S, (island' (.comp (CExpr.mapSig f a) (CExpr.mapSig f b)) ||
      occReadNode carries' (CExpr.mapSig f a) (CExpr.mapSig f b)) = false →
      (island (.comp a b) || occReadNode carries a b) = false := by
    intro a b hab
    rw [show CExpr.comp (CExpr.mapSig f a) (CExpr.mapSig f b) = CExpr.mapSig f (.comp a b) from rfl, hisl,
      occReadNode_mapSig f hc] at hab
    exact hab
  induction h with
  | root => exact ⟨v₀, RowVisits.root, rfl⟩
  | @compL v a b _ hn hab ih =>
      obtain ⟨v', hv', rfl⟩ := ih
      obtain ⟨a', b', hn', rfl, rfl⟩ := mapSig_eq_comp_inv (f := f) (c := v'.node) hn
      exact ⟨_, RowVisits.compL hv' hn' (hback a' b' hab),
        congrArg CoreVisit.row (CoreVisit.mapSigWith_armCL Wk (⟨v', 1, fun _ => 1, v'.σ⟩ : CoreVisit.Of Wk)
          a' b')⟩
  | @compR v a b _ hn hab ih =>
      obtain ⟨v', hv', rfl⟩ := ih
      obtain ⟨a', b', hn', rfl, rfl⟩ := mapSig_eq_comp_inv (f := f) (c := v'.node) hn
      exact ⟨_, RowVisits.compR hv' hn' (hback a' b' hab),
        congrArg CoreVisit.row (CoreVisit.mapSigWith_armCR Wk hf hin hi ho
          (⟨v', 1, fun _ => 1, v'.σ⟩ : CoreVisit.Of Wk) a' b')⟩
  | @tensorL v a b _ hn ih =>
      obtain ⟨v', hv', rfl⟩ := ih
      obtain ⟨a', b', hn', rfl, rfl⟩ := mapSig_eq_tensor_inv (f := f) (c := v'.node) hn
      exact ⟨_, RowVisits.tensorL hv' hn',
        congrArg CoreVisit.row (CoreVisit.mapSigWith_armTL Wk hin hout hi ho
          (⟨v', 1, fun _ => 1, v'.σ⟩ : CoreVisit.Of Wk) a' b')⟩
  | @tensorR v a b _ hn ih =>
      obtain ⟨v', hv', rfl⟩ := ih
      obtain ⟨a', b', hn', rfl, rfl⟩ := mapSig_eq_tensor_inv (f := f) (c := v'.node) hn
      exact ⟨_, RowVisits.tensorR hv' hn',
        congrArg CoreVisit.row (CoreVisit.mapSigWith_armTR Wk (⟨v', 1, fun _ => 1, v'.σ⟩ : CoreVisit.Of Wk) a' b'
          hin hout)⟩

include hf hin hout hi ho in
/-- **The output selected words of the rows reached in the walk with the coupons mapped have the output letters of
their expansions** at an expansion of the mapped expressions that is the mapped expansion (Lemmas 14.34 and 14.36), when
those of the rows reached in the walk have them. -/
theorem RowVisits.outLetters_mapSigWith {carries : Fin S.coupons → Bool} {carries' : Fin S'.coupons → Bool}
    (hc : ∀ k, carries' (f k) = carries k) {island : CExpr S → Bool} {island' : CExpr S' → Bool}
    (hisl : ∀ c, island' (CExpr.mapSig f c) = island c) {v₀ : RowVisit S H (Fin N → Fin q) (fun z => (Wk.AL z).Sel) d}
    (X : CompressedExpansion S) (X' : CompressedExpansion S')
    (hX : ∀ c, CExpr.expandVars X' Wk.ws (CExpr.mapSig f c) = (CExpr.expandVars X Wk.ws c).map (mapRes f hin hout))
    (D : (Fin N → Fin q) → Prop)
    (hlet : ∀ v, RowVisits Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL carries island v₀ v → ∀ z, D z →
      ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X Wk.ws v.node = some (E, ps) →
        TSel.letters (v.outSel readers Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL z) = E.2.1) :
    ∀ v, RowVisits (Wk.mapSigWith f i o).code (Wk.mapSigWith f i o).act (Wk.mapSigWith f i o).inProgram
      (Wk.mapSigWith f i o).outP (Wk.mapSigWith f i o).ws (Wk.mapSigWith f i o).AL (Wk.mapSigWith f i o).HoutL
      carries' island' (v₀.mapNode f) v → ∀ z, D z →
      ∀ {E : Σ u v, OExpr S' u v} {ps : List ℕ}, CExpr.expandVars X' (Wk.mapSigWith f i o).ws v.node = some (E, ps) →
        TSel.letters (v.outSel readers (Wk.mapSigWith f i o).code (Wk.mapSigWith f i o).act
          (Wk.mapSigWith f i o).inProgram (Wk.mapSigWith f i o).outP (Wk.mapSigWith f i o).ws (Wk.mapSigWith f i o).AL
          (Wk.mapSigWith f i o).HoutL z) = E.2.1 := by
  intro v hv z hz E ps hE
  obtain ⟨v', hv', rfl⟩ := RowVisits.exists_of_mapSigWith Wk hf hin hout hi ho hc hisl hv
  have hE' : (CExpr.expandVars X Wk.ws v'.node).map (mapRes f hin hout) = some (E, ps) := (hX v'.node).symm.trans hE
  cases h0 : CExpr.expandVars X Wk.ws v'.node with
  | none =>
      rw [h0] at hE'
      cases hE'
  | some r =>
      rw [h0] at hE'
      cases hE'
      have e := CoreVisit.outSel_mapSigWith (f := f) (Wk := Wk) (hf := hf) (hin := hin) (hi := hi) (ho := ho)
        (readers := readers) (⟨v', 1, fun _ => 1, v'.σ⟩ : CoreVisit.Of Wk) z
      exact (congrArg TSel.letters e).trans (hlet v' hv' z hz (E := r.1) (ps := r.2) h0)

end Converse

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Tables

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **An expansion at a table holds alike at every table extending it.** -/
theorem expandVars_datumExpansionAt_of_sub (lo : Letter → Fin R.letters)
    (hd : ∀ a, lo (dualLetter a) = R.dual (lo a)) (rail : Letter → Bool)
    (t t' : ℕ → (u v : Word) → Option (OExpr R.signature (u.map lo) (v.map lo)))
    (hsub : ∀ l u v e, t l u v = some e → t' l u v = some e) (ws : WordProgram) (c : CExpr R.signature)
    {E : Σ u v, OExpr R.signature u v} {ps : List ℕ}
    (h : CExpr.expandVars (datumExpansionAt lo hd rail t) ws c = some (E, ps)) :
    CExpr.expandVars (datumExpansionAt lo hd rail t') ws c = some (E, ps) := by
  rw [expandVars_congr_tables lo hd rail t t' ws c
    (tablesAll_imp (fun l s u hs => by
      obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hs
      have he' : t l (portWordAt ws s) (portWordAt ws u) = some e := he
      rw [hsub _ _ _ _ he', he'] ; rfl) c (tablesAll_of_expandVars _ ws c h))]
  exact h

end Tables

section Mirror

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature)
  (X' : CompressedExpansion R₀.withMirrors.signature) (ws : WordProgram)
  (stripL : ℕ → Bool) (Φ : H → ℕ → ℕ → ℕ × Bool → ℕ × Bool → Prop) (c : CExpr R₀.signature)

set_option hygiene false in
/-- The walk of a core with its coupons mapped into the signature with mirrors, at the output permutations of the
expressions with mirrors. -/
local notation "𝕎ₘ" => CoreWalk.mapSigWith R₀.embedIdx Wk i (EvenProg.outPC (R₀ := R₀.withMirrors) T X' ws)

set_option hygiene false in
/-- Its probe evaluator. -/
local notation "𝔼ₘ" => CoreEval.mapSigWith (f := R₀.embedIdx) Ev i (EvenProg.outPC (R₀ := R₀.withMirrors) T X' ws)

/-- **A fact at the strip tables of a text, of the right lift, the offset, the label and the two ports, holds at the
word subdivisions reached in the walk with mirrors** (Lemmas 14.36 and 14.37): for the walk `Wk` of the text
and its walk with the coupons mapped into the signature with mirrors, when the fact holds at every strip table of the
text from its root `v₀` at the right lift `1` and the offset `0`, it holds at the right lift, the offset and the table
of every word subdivision reached from the mapped root of an island core `.comp cl U` reached by the walk of the
text. -/
theorem wordNodesFit_strip_ports_reached_mirror {R : RecordDatum L} {readers : Fin R₀.letters → ℕ} {d : ℕ}
    {mv : R.Perms → H → List (Σ a : Fin R₀.letters, Fin (readers a)) → List (Σ a : Fin R₀.letters, Fin (readers a))}
    {N q : ℕ} (Wk : CoreWalk R R₀.signature H d mv (Fin N → Fin q))
    {laws : R.Laws} {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ]
    {val' : Λ →* L.Kˣ} (Ev : CoreEval Wk M hsize Λ val')
    (hlet : ∀ y, X'.letterOf y = X.letterOf y)
    (i : CExpr R₀.withMirrors.signature → H) (hi : ∀ c', i (CExpr.mapSig R₀.embedIdx c') = Wk.inProgram c')
    (ho : ∀ c', EvenProg.outPC (R₀ := R₀.withMirrors) T X' ws (CExpr.mapSig R₀.embedIdx c') = Wk.outP c')
    {carries₀ : Fin R₀.signature.coupons → Bool} (carries : Fin R₀.withMirrors.signature.coupons → Bool)
    (hcar : ∀ k, carries (R₀.embedIdx k) = carries₀ k)
    {island₀ : CExpr R₀.signature → Bool} {island : CExpr R₀.withMirrors.signature → Bool}
    (hisl : ∀ c', island (CExpr.mapSig R₀.embedIdx c') = island₀ c')
    {v₀ V : RowVisit R₀.signature H (Fin N → Fin q) (fun z => (Wk.AL z).Sel) d}
    (hv : RowVisits Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL carries₀ island₀ v₀ V)
    (hρ₀ : v₀.ρ = 1) (hc₀ : v₀.node = c) (hoff₀ : v₀.off = 0)
    {cl U : CExpr R₀.signature} (hn : V.node = .comp cl U) (leafL : ℕ → Bool) (nC t β : ℕ)
    (h₀ : WordNodesFit T X ws (fun ρ J off => ∀ l a b, J = .table l a b → stripL l = true → Φ ρ off l a b) 1 c 0) :
    ∀ w tv st' l a b rest, CoreReachedAt (𝕎ₘ) (𝔼ₘ) leafL nC carries
      (CoreVisit.armCR (𝕎ₘ) (CoreVisit.ofRow (𝕎ₘ) (V.mapNode R₀.embedIdx)) (CExpr.mapSig R₀.embedIdx cl)
        (CExpr.mapSig R₀.embedIdx U), t, β) (w, tv, st') →
      w.row.node = .comp (.table l a b) rest → stripL l = true → Φ w.row.ρ w.row.off l a b := by
  have hv' := RowVisits.mapSigWith Wk (embedIdx_injective R₀) R₀.input_embedIdx R₀.output_embedIdx hi ho hcar
    hisl hv
  have hn' : (V.mapNode R₀.embedIdx).node = .comp (CExpr.mapSig R₀.embedIdx cl) (CExpr.mapSig R₀.embedIdx U) := by
    show CExpr.mapSig R₀.embedIdx V.node = _
    rw [hn]
    rfl
  have hm := wordNodesFit_mapSig (R₀ := R₀) T R₀.embedIdx R₀.output_embedIdx X X' ws hlet
    (Q := fun ρ J off => ∀ l a b, J = .table l a b → stripL l = true → Φ ρ off l a b)
    (Q' := fun ρ J off => ∀ l a b, J = .table l a b → stripL l = true → Φ ρ off l a b)
    (fun _ l s t off h l' a' b' he' => by
      cases he'
      exact h _ _ _ rfl)
    (fun _ _ _ _ _ _ _ he' => by cases he')
    (fun _ _ _ _ _ _ _ he' => by cases he')
    (fun _ _ _ _ _ _ _ he' => by cases he') 1 c 0 h₀
  have hfit₀ : WordNodesFit (R₀ := R₀.withMirrors) T X' ws (fun ρ J off => ∀ l a b, J = .table l a b →
      stripL l = true → Φ ρ off l a b)
      (v₀.mapNode R₀.embedIdx).ρ (v₀.mapNode R₀.embedIdx).node (v₀.mapNode R₀.embedIdx).off := by
    show WordNodesFit (R₀ := R₀.withMirrors) T X' ws _ v₀.ρ (CExpr.mapSig R₀.embedIdx v₀.node) v₀.off
    rw [hρ₀, hc₀, hoff₀]
    exact hm
  have hroot := wordNodesFit_coreRoot (R₀ := R₀.withMirrors) T X' ws (𝕎ₘ) carries island
    (fun _ => rfl) hv' hfit₀ hn'
  intro w tv st' l a b rest hw hnode hsl
  have hw' := wordNodesFit_coreReached (R₀ := R₀.withMirrors) T X' ws (𝕎ₘ) (𝔼ₘ) leafL nC carries
    (fun _ => rfl) hw hroot
  change WordNodesFit _ _ _ _ w.row.ρ w.row.node w.row.off at hw'
  rw [hnode] at hw'
  exact hw'.1 l a b rfl hsl

end Mirror

end SymPlGH.Record.Direct
