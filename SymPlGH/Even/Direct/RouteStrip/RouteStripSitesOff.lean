module

public import SymPlGH.Even.Direct.RouteStrip.RouteStripReads
public import SymPlGH.Evaluation.Odd.Record.Core.CoreStripSites
/-!
# The word subdivisions of a core at the route have pairwise distinct offsets

See Lemmas 14.36 and 14.37 (the postfix tokens and their records).

The sites of the walk of a core lie at pairwise distinct tokens (`coreVisitSites_pairwise`), and two word subdivisions
of the expression at distinct root tokens have distinct offsets (`strip_start_of_off`, `strip_root_of_start`). So the
list of the word subdivisions of a core has pairwise distinct offsets (`coreStripSites_pairwise`), the hypothesis
`hoff` of the segment of the word tables of the core.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CToken)

/-- **The sites of the walk of a core lie at pairwise distinct tokens.** -/
theorem coreVisitSites_pairwise {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] (inProgram outP : CExpr S → H)
    (carries : Fin S.coupons → Bool) (islC : CExpr S → Bool) (U : CExpr S) (a : ℕ) (ρ : H) :
    (coreVisitSites inProgram outP carries islC U a ρ).Pairwise fun ts ts' => ts.1 ≠ ts'.1 := by
  unfold coreVisitSites
  refine List.Pairwise.filterMap _ ?_ (List.nodup_range)
  intro i j hij st hst st' hst'
  obtain ⟨u, -, rfl⟩ := Option.map_eq_some_iff.mp hst
  obtain ⟨u', -, rfl⟩ := Option.map_eq_some_iff.mp hst'
  simpa using hij

section Route

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {Tb : EvenTables M hsize Λ val}
  {LB : LedgerOps Λ} {Gl : List ℕ} {R₀ : RecordDatum L} {H : Type} [Group H] [Fintype H] [DecidableEq H] {d : ℕ}
  {T : LiftedLetters RT R₀.letters H} {act : H → RT.Perms → RT.Perms}
  {X : SymPlGH.Record.Direct.CompressedExpansion R₀.signature}
  {letterP : Program (ℕ × Bool) ℕ SymPlGH.Record.Direct.CompileProg.PB SymPlGH.Record.Direct.CompileProg.NB}
  {letter_run : ∀ x, letterP.run x = (X.letterOf x).val} {code : RT.Perms ↪ Fin d} {d₀ : ℕ}
  {code₀ : R₀.Perms ↪ Fin d₀} {c : CExpr R₀.signature} {P₀ : SymPlGH.Record.Direct.DecoProgram}
  {y : List (Fin d)} {b : TDBase Tb Gl} {e : WEnvL Tb Gl R₀ H d}
  {locLP stripLP leafLP : Program ℕ Bool SymPlGH.Record.Direct.CompileProg.NB SymPlGH.Record.Direct.CompileProg.BB}
  {localL stripL leafL : ℕ → Bool}

/-- A site of the walk of a core with the kind code `2` is at the root token of a word subdivision. -/
theorem site_strip_root (he : (envLP Tb LB Gl T X letterP letter_run code act code₀).run (((c, P₀), y), b) = e)
    (hlocL : ∀ l, locLP.run l = localL l) (hstripL : ∀ l, stripLP.run l = stripL l)
    (hleafL : ∀ l, leafLP.run l = leafL l) (inProgram outP : CExpr R₀.signature → H)
    (carries : Fin R₀.signature.coupons → Bool) {U : CExpr R₀.signature} {a wU : ℕ} (hU : SubAt c 0 0 U a wU)
    (ρ : H) {ts : ℕ × H × H} (hts : ts ∈ coreVisitSites inProgram outP carries (isLeafC leafL) U a ρ)
    (hk : (routeKindP Tb LB Gl R₀ H d code₀ locLP stripLP leafLP).run (e, ts.1) = 2) :
    ∃ s q v, SubAt c 0 0 s q v ∧ rootAt q s = ts.1 ∧ isStripC stripL s = true := by
  unfold coreVisitSites at hts
  obtain ⟨i, -, hmap⟩ := List.mem_filterMap.mp hts
  obtain ⟨st, hst, rfl⟩ := Option.map_eq_some_iff.mp hmap
  obtain ⟨s', q', v', hs', hr⟩ := tokenSitesOf_some inProgram outP carries (isLeafC leafL) U ρ 1 a wU i st hst
  have hsc := subAt_trans hU hs'
  refine ⟨s', q', v', hsc, hr, ?_⟩
  have hkd := routeKindP_kind he hlocL hstripL hleafL SubAt.refl s' q' v' hsc
  rw [hr] at hkd
  exact isStripC_of_kind (by rw [← hkd]; exact hk)

/-- **The word subdivisions of a core at the route have pairwise distinct offsets** (Lemma 14.36). -/
theorem coreStripSites_pairwise
    (he : (envLP Tb LB Gl T X letterP letter_run code act code₀).run (((c, P₀), y), b) = e)
    (hlocL : ∀ l, locLP.run l = localL l) (hstripL : ∀ l, stripLP.run l = stripL l)
    (hleafL : ∀ l, leafLP.run l = leafL l) (inProgram outP : CExpr R₀.signature → H)
    (carries : Fin R₀.signature.coupons → Bool) {G : Type} (jbAt : ℕ → G) (mAt : ℕ → ℕ)
    {U : CExpr R₀.signature} {pc tq wU : ℕ} (hU : SubAt c 0 0 U tq wU) (ρ : H) :
    (coreStripSites inProgram outP carries (isLeafC leafL)
      (fun t => (routeKindP Tb LB Gl R₀ H d code₀ locLP stripLP leafLP).run (e, t)) (routeOffAt (LB := LB) e)
      jbAt mAt (pc, U, tq, ρ)).Pairwise fun ent ent' => ent.1 ≠ ent'.1 := by
  unfold coreStripSites
  refine List.pairwise_flatMap.mpr ⟨fun ts _ => ?_, ?_⟩
  · split <;> simp
  · refine (coreVisitSites_pairwise inProgram outP carries (isLeafC leafL) U tq ρ).imp_of_mem ?_
    intro ts ts' hts hts' hne ent hent ent' hent' hoff
    split at hent
    · split at hent'
      · rename_i hk hk'
        simp only [List.mem_singleton] at hent hent'
        subst hent hent'
        obtain ⟨s, q, v, hs, hr, hst⟩ := site_strip_root he hlocL hstripL hleafL inProgram outP carries hU ρ hts hk
        obtain ⟨s', q', v', hs', hr', hst'⟩ := site_strip_root he hlocL hstripL hleafL inProgram outP carries hU ρ hts' hk'
        have ho : routeOffAt (LB := LB) e ts.1 = routeOffAt (LB := LB) e ts'.1 := hoff
        rw [← hr, ← hr', routeOffAt_root he hs, routeOffAt_root he hs'] at ho
        have hq := strip_start_of_off c hs hs' hst hst' ho
        subst hq
        have hroot := strip_root_of_start code₀ (SymPlGH.Record.Direct.eraseDecorated P₀) [] c hs hs' hst hst'
        exact hne (by rw [← hr, ← hr', hroot])
      · simp at hent'
    · simp at hent

end Route

end SymPlGH.Evaluation.Odd.Record.EvenProg
