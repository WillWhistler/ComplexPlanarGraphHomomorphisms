module

public import SymPlGH.Even.Direct.Route.RouteVisitPositions
public import SymPlGH.Even.Direct.Route.RouteLiftedU
public import SymPlGH.Even.Direct.Route.RouteLiftNatural
public import SymPlGH.Even.Direct.Route.RouteHLeaf
public import SymPlGH.Even.Direct.Route.RouteIslandCore
public import SymPlGH.Even.Direct.Even.EvenRouteCompile

/-!
# The coupons of the leaves of the walk of the route

For Lemma 14.24: at a gate the permutations of the two words agree. This holds also for a transport,
and for cups and caps by the inverse rule. Such a map needs no nontrivial list; the table keys have
`d_f = 1`, and only the occurrences are twisted. The
genuine cups and caps are natural (Section 14), and the entries of the table of the route are forced at the typed datum
up to their read layers (Lemma 14.37).

The leaves of the walk of a text of the route other than its occurrences are readers, layers of readers, identities,
read cups, caps (read, or unread at a rail word) and table entries over the expansion of the route
(`EvenDatumCore.routeExpansion`). At every lift their coupons are natural at the typed datum (`routeLeaf_hnat`): the
genuine cups and caps of the untyped letters are read as the genuine cups and caps of their typed letters
(`naturalAll_datumCup`, `naturalAll_datumCap`), and every table entry is forced at the typed datum up to its read
layers. They are untwisted (`routeLeaf_hunt`): the cups and caps by the inverse permutation of the dual letter, the
table entries by the datum of the route. The cap of a word, read or unread at a rail word, has its coupons forced
and is untwisted where the caps of its letters are (`couponsAll_wordCapAt`, `untwisted_wordCapAt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The caps of a word, read or unread at a rail word -/

section WordCaps

/-- **The cap of a word has its coupons forced where the caps of the letters are**, read or unread. -/
theorem couponsAll_wordCapAt {n : ℕ} {S : CouponSignature n} {good : Fin S.coupons → Prop}
    (lo : Letter → Fin n) (letterCap : ∀ a : Letter, OExpr S [lo (dualLetter a), lo a] [])
    (hcap : ∀ a, ForcedBy good (letterCap a)) (rail : Letter → Bool) (w : Word) :
    CouponsAll good (wordCapAt lo letterCap rail w) := by
  unfold wordCapAt
  split
  · exact couponsAll_of_forcedBy _ (forcedBy_wordCap lo _ hcap _)
  · show CouponsAll good (readsOn _) ∧ CouponsAll good (wordCap lo letterCap w)
    exact ⟨couponsAll_of_isReadLayer _ (isReadLayer_readsOn _), couponsAll_of_forcedBy _ (forcedBy_wordCap lo _ hcap _)⟩

/-- **The cap of a word of the datum is untwisted** under the mate law, read or unread. -/
theorem untwisted_wordCapAt {H : Type} [Group H] {L : ExactFieldPresentation} {R : RecordDatum L}
    (τ : Fin R.letters → H) (lo' : Letter → Fin R.letters) (hdual : ∀ a, lo' (dualLetter a) = R.dual (lo' a))
    (hτ : ∀ a, τ (lo' (dualLetter a)) = (τ (lo' a))⁻¹) (rail : Letter → Bool) (w : Word) :
    SymPlGH.Evaluation.Odd.Record.Expr.Untwisted τ (wordCapAt lo' (letterCapOf lo' hdual) rail w) := by
  unfold wordCapAt
  split
  · exact untwisted_wordCap τ lo' _ (untwisted_letterCapOf τ lo' hdual hτ) w
  · exact untwisted_readCap τ lo' hdual hτ w

end WordCaps

section Coupons

variable {V : Type} [Fintype V] [DecidableEq V] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)) {L : ExactFieldPresentation} (f : ℂ → L.K)
  (conj : L.K →+* L.K) (s : Letter → Equiv.Perm V) (laws : (C.datum f conj).Laws)
  (C₀ : EvenDatumCore K' e names dimOf)
  (A : Equiv.Perm V → Matrix (C.datum f conj).Reg (C.datum f conj).Reg L.K)

/-- **The genuine cups of the untyped letters are natural at the typed datum at every lift**
(Lemma 14.24 and Section 14;
`liftNatural_of_cupTable`): the matrix of the genuine cup of an untyped letter has the entries of a genuine cup. -/
theorem naturalAll_datumCup (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹) (hA1 : A 1 = 1)
    (hf₀ : ∀ z ∈ C₀.complexData.entries, L.complexEmbedding (f z) = z)
    (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z) (b : Fin (2 * names.length)) :
    NaturalAll (routeLiftedU C f conj s C₀) A laws (routeMat C₀ f conj) (datumCup (C₀.datum f conj) b) := by
  have hin₀ : (routeSignature C₀ f conj).input (datumCup (C₀.datum f conj) b) = [] :=
    datumCup_input (C₀.datum f conj) b
  have hout₀ : (routeSignature C₀ f conj).output (datumCup (C₀.datum f conj) b) = [b, dualAt b] :=
    datumCup_output (C₀.datum f conj) b
  have hk : ∀ o i, routeMat C₀ f conj (datumCup (C₀.datum f conj) b) o i =
      cupTable (idxList (routeLifted C f conj s).dim
          ((routeSignature C₀ f conj).output (datumCup (C₀.datum f conj) b)) o)
        (idxList (routeLifted C f conj s).dim ((routeSignature C₀ f conj).input (datumCup (C₀.datum f conj) b)) i) := by
    refine entries_eq_of_heq_idx (d := (routeLifted C f conj s).dim)
      (M := routeMat C₀ f conj (datumCup (C₀.datum f conj) b)) (M' := (C₀.datum f conj).cup b) hin₀ hout₀
      (RecordDatum.heq_signatureMat_datumCup (R := C₀.datum f conj) b) cupTable ?_
    rintro ⟨x, y, ⟨⟩⟩ ⟨⟩
    exact (C₀.cupsGenuine hf₀ b x y).trans (by simp [idxList, cupTable])
  exact fun ρ => liftNatural_of_cupTable C f conj s laws A (routeMat C₀ f conj) mate hA1 hf _ b hin₀ hout₀ hk ρ

/-- **The genuine caps of the untyped letters are natural at the typed datum at every lift**
(Lemma 14.24 and Section 14;
`liftNatural_of_capTable`): the matrix of the genuine cap of an untyped letter has the entries of a genuine cap. -/
theorem naturalAll_datumCap (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹) (hA1 : A 1 = 1)
    (hf₀ : ∀ z ∈ C₀.complexData.entries, L.complexEmbedding (f z) = z)
    (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z) (b : Fin (2 * names.length)) :
    NaturalAll (routeLiftedU C f conj s C₀) A laws (routeMat C₀ f conj) (datumCap (C₀.datum f conj) b) := by
  have hin₀ : (routeSignature C₀ f conj).input (datumCap (C₀.datum f conj) b) = [dualAt b, b] :=
    datumCap_input (C₀.datum f conj) b
  have hout₀ : (routeSignature C₀ f conj).output (datumCap (C₀.datum f conj) b) = [] :=
    datumCap_output (C₀.datum f conj) b
  have hk : ∀ o i, routeMat C₀ f conj (datumCap (C₀.datum f conj) b) o i =
      capTable (idxList (routeLifted C f conj s).dim
          ((routeSignature C₀ f conj).output (datumCap (C₀.datum f conj) b)) o)
        (idxList (routeLifted C f conj s).dim ((routeSignature C₀ f conj).input (datumCap (C₀.datum f conj) b)) i) := by
    refine entries_eq_of_heq_idx (d := (routeLifted C f conj s).dim)
      (M := routeMat C₀ f conj (datumCap (C₀.datum f conj) b)) (M' := (C₀.datum f conj).cap b) hin₀ hout₀
      (RecordDatum.heq_signatureMat_datumCap (R := C₀.datum f conj) b) capTable ?_
    rintro ⟨⟩ ⟨x, y, ⟨⟩⟩
    exact (C₀.capsGenuine hf₀ b x y).trans (by simp [idxList, capTable])
  exact fun ρ => liftNatural_of_capTable C f conj s laws A (routeMat C₀ f conj) mate hA1 hf _ b hin₀ hout₀ hk ρ

variable (rail : Letter → Bool)
  (table : ℕ → (u v : Word) → Option (OExpr (C₀.datum f conj).signature (u.map C₀.lo) (v.map C₀.lo)))

/-- **The coupons of the leaves of the route other than the occurrences are natural at the typed datum at every lift**
(the field `hnat` of the walk of a text of the route; Lemmas 14.24 and 14.37 and Section 14): readers, layers of
readers and identities have no coupon; a read cup is the genuine cups of the letters followed by a reader layer, a cap
the genuine caps of the letters, after a reader layer off the rail words; a table entry is forced at the typed datum
up to its read layers (`hforced`, the entries of the table of the route). -/
theorem routeLeaf_hnat (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹) (hA1 : A 1 = 1)
    (hf₀ : ∀ z ∈ C₀.complexData.entries, L.complexEmbedding (f z) = z)
    (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
    (hforced : ∀ l us vs e', table l us vs = some e' → ForcedRBy (RouteLiftNat C₀ C f conj s laws A) e')
    (ws : WordProgram) :
    ∀ g : CExpr (C₀.datum f conj).signature, IsLeafC g → (∀ k, g ≠ .occ k) →
    ∀ {E : Σ u v, OExpr (C₀.datum f conj).signature u v} {ps' : List ℕ},
    CExpr.expandVars (C₀.routeExpansion f conj rail table) ws g = some (E, ps') →
      CouponsAll (NaturalAll (routeLiftedU C f conj s C₀) A laws (routeMat C₀ f conj)) E.2.2 := by
  have hcup : ∀ a : Letter, ForcedBy (NaturalAll (routeLiftedU C f conj s C₀) A laws (routeMat C₀ f conj))
      (letterCupOf C₀.lo (C₀.lo_dual_datum (f := f) (conj := conj)) a) := by
    intro a
    unfold letterCupOf
    exact (forcedBy_castTarget _ _).mpr ((forcedBy_castSource _ _).mpr
      (naturalAll_datumCup C f conj s laws C₀ A mate hA1 hf₀ hf (C₀.lo a)))
  have hcap : ∀ a : Letter, ForcedBy (NaturalAll (routeLiftedU C f conj s C₀) A laws (routeMat C₀ f conj))
      (letterCapOf C₀.lo (C₀.lo_dual_datum (f := f) (conj := conj)) a) := by
    intro a
    unfold letterCapOf
    exact (forcedBy_castTarget _ _).mpr ((forcedBy_castSource _ _).mpr
      (naturalAll_datumCap C f conj s laws C₀ A mate hA1 hf₀ hf (C₀.lo a)))
  intro g hg hk E ps' hE
  cases g with
  | occ k => exact absurd rfl (hk k)
  | read a =>
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hE
      obtain ⟨rfl, -⟩ := hE
      trivial
  | select ls =>
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hE
      obtain ⟨rfl, -⟩ := hE
      exact couponsAll_of_isReadLayer _ (isReadLayer_readsOn ls)
  | identity w =>
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hE
      obtain ⟨rfl, -⟩ := hE
      trivial
  | table l a b =>
      obtain ⟨e', he', hEe⟩ := Option.map_eq_some_iff.mp hE
      simp only [Prod.mk.injEq] at hEe
      obtain ⟨rfl, -⟩ := hEe
      exact couponsAll_of_forcedRBy e' (hforced l _ _ e' he')
  | cup w =>
      simp only [CExpr.expandVars, EvenDatumCore.routeExpansion, datumExpansionAt, Option.map_some,
        Option.some.injEq, Prod.mk.injEq] at hE
      obtain ⟨rfl, -⟩ := hE
      show CouponsAll _ (wordCup C₀.lo _ (portWordAt ws w)) ∧ CouponsAll _ (readsOn _)
      exact ⟨couponsAll_of_forcedBy _ (forcedBy_wordCup C₀.lo _ hcup _),
        couponsAll_of_isReadLayer _ (isReadLayer_readsOn _)⟩
  | cap w =>
      simp only [CExpr.expandVars, EvenDatumCore.routeExpansion, datumExpansionAt, Option.map_some,
        Option.some.injEq, Prod.mk.injEq] at hE
      obtain ⟨rfl, -⟩ := hE
      exact couponsAll_wordCapAt C₀.lo _ hcap rail _
  | comp f g => exact hg.elim
  | tensor f g => exact hg.elim

/-- **The leaves of the route other than the occurrences are untwisted** (the field `hunt` of the walk of a text of the
route; Lemma 14.24): readers, layers of readers and identities have no coupon; the genuine cup and cap of
a letter are untwisted by the inverse permutation of its dual; the table entries are untwisted (`htabU`, every entry of
the table of the route has `d_f = 1`). -/
theorem routeLeaf_hunt (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹)
    (htabU : ∀ l u v e', table l u v = some e' →
      SymPlGH.Evaluation.Odd.Record.Expr.Untwisted (routeLifted C f conj s).σ e')
    (ws : WordProgram) :
    ∀ g : CExpr (C₀.datum f conj).signature, IsLeafC g → (∀ k, g ≠ .occ k) →
    ∀ {E : Σ u v, OExpr (C₀.datum f conj).signature u v} {ps' : List ℕ},
    CExpr.expandVars (C₀.routeExpansion f conj rail table) ws g = some (E, ps') →
      SymPlGH.Evaluation.Odd.Record.Expr.Untwisted (routeLiftedU C f conj s C₀).σ E.2.2 := by
  have hτ : ∀ a, (routeLiftedU C f conj s C₀).σ (C₀.lo (dualLetter a)) =
      ((routeLiftedU C f conj s C₀).σ (C₀.lo a))⁻¹ :=
    routeLifted_σ_lo_dual C f conj s C₀ mate
  intro g hg hk E ps' hE
  cases g with
  | occ k => exact absurd rfl (hk k)
  | read a =>
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hE
      obtain ⟨rfl, -⟩ := hE
      trivial
  | select ls =>
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hE
      obtain ⟨rfl, -⟩ := hE
      exact untwisted_readsOn _ ls
  | identity w =>
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hE
      obtain ⟨rfl, -⟩ := hE
      trivial
  | table l a b =>
      obtain ⟨e', he', hEe⟩ := Option.map_eq_some_iff.mp hE
      simp only [Prod.mk.injEq] at hEe
      obtain ⟨rfl, -⟩ := hEe
      exact htabU l _ _ e' he'
  | cup w =>
      simp only [CExpr.expandVars, EvenDatumCore.routeExpansion, datumExpansionAt, Option.map_some,
        Option.some.injEq, Prod.mk.injEq] at hE
      obtain ⟨rfl, -⟩ := hE
      exact untwisted_readCup (R := C₀.datum f conj) (routeLiftedU C f conj s C₀).σ C₀.lo
        (C₀.lo_dual_datum (f := f) (conj := conj)) hτ _
  | cap w =>
      simp only [CExpr.expandVars, EvenDatumCore.routeExpansion, datumExpansionAt, Option.map_some,
        Option.some.injEq, Prod.mk.injEq] at hE
      obtain ⟨rfl, -⟩ := hE
      exact untwisted_wordCapAt (R := C₀.datum f conj) (routeLiftedU C f conj s C₀).σ C₀.lo
        (C₀.lo_dual_datum (f := f) (conj := conj)) hτ rail _
  | comp f g => exact hg.elim
  | tensor f g => exact hg.elim

end Coupons

end SymPlGH.Record.Direct
