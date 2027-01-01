module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreReadRoute
public import SymPlGH.Evaluation.Odd.Record.Core.CoreWtKeysReached

/-!
# Every reached word subdivision of a core is listed

Lemmas 14.36 and 14.37. The site at the root token of a reached visit of the walk of a core is its
right lift and its twist (`walkVisits_site_root`), so from a start with the twist `1` every reached visit is listed by
the sites of the core (`coreVisitSites_of_reached`), and every reached visit whose root token has the kind `2` is
listed among the word subdivisions of the core, with its offset, its right lift, its datum and its length
(`coreStripSites_of_reached`): the converse of `coreStripSites_reached`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Record.Direct (CExpr)
open EvenProg (rootAt)

section Reached

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {readers : Fin n → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {N q : ℕ}
  {Wk : CoreWalk R S H d mv (Fin N → Fin q)} {Ev : CoreEval Wk M hsize Λ val} {leafL : ℕ → Bool} {nC : ℕ}
  {carries : Fin S.coupons → Bool}

/-- **Every reached visit of the walk of a core is listed by its sites** (Lemma 14.37): from a start with the twist
`1`, at its root token, with its right lift and its twist. -/
theorem coreVisitSites_of_reached {p₀ : CoreVisit.Of Wk × ℕ × ℕ} (h1 : p₀.1.s = 1) {p : CoreVisit.Of Wk × ℕ × ℕ}
    (hp : CoreReachedAt Wk Ev leafL nC carries p₀ p) :
    (rootAt p.2.1 p.1.row.node, p.1.row.ρ, p.1.s) ∈
      coreVisitSites Wk.inProgram Wk.outP carries (isLeafC leafL) p₀.1.row.node p₀.2.1 p₀.1.row.ρ := by
  have ha : SiteArms Wk.inProgram Wk.outP (fun p : CoreVisit.Of Wk × ℕ × ℕ => p.1.row.node) (fun p => p.1.row.ρ)
      (fun p => p.1.s) (fun p => p.2.1) (CoreVisit.atCL Wk) (CoreVisit.atCR Wk Ev leafL nC carries)
      (CoreVisit.atTL Wk) (CoreVisit.atTR Wk Ev leafL nC carries) :=
    ⟨fun _ _ _ => ⟨rfl, rfl, rfl, rfl⟩, fun _ _ _ => ⟨rfl, rfl, rfl, rfl⟩, fun _ _ _ => ⟨rfl, rfl, rfl, rfl⟩,
      fun _ _ _ => ⟨rfl, rfl, rfl, rfl⟩⟩
  obtain ⟨hle, -, -⟩ := walkVisits_sites Wk.inProgram Wk.outP carries (isLeafC leafL) _ _ _ _ _ _ _ _ ha hp
  have hr := walkVisits_site_root Wk.inProgram Wk.outP carries (isLeafC leafL) _ _ _ _ _ _ _ _ ha hp
  rw [h1] at hr
  have hpos := EvenProg.tokens_length_pos p.1.row.node
  refine (mem_coreVisitSites_iff Wk.inProgram Wk.outP carries (isLeafC leafL)).mpr
    ⟨rootAt p.2.1 p.1.row.node - p₀.2.1, ?_, ?_⟩
  · show rootAt p.2.1 p.1.row.node = p₀.2.1 + (rootAt p.2.1 p.1.row.node - p₀.2.1)
    unfold rootAt
    omega
  · rw [List.getD_eq_getElem?_getD] at hr
    cases h : (tokenSitesOf Wk.inProgram Wk.outP carries (isLeafC leafL) p₀.1.row.node p₀.1.row.ρ 1)[rootAt p.2.1
      p.1.row.node - p₀.2.1]? with
    | none => rw [h] at hr; simp at hr
    | some o => rw [h] at hr; simp only [Option.getD_some] at hr; rw [hr]

/-- **Every reached word subdivision of the walk of a core is listed** (Lemmas 14.36 and 14.37): from a start with the
twist `1`, a reached visit whose root token has the kind `2` is an entry of the list of the word subdivisions of the
core, with the offset, the datum and the length at its root token and its right lift. -/
theorem coreStripSites_of_reached {p₀ : CoreVisit.Of Wk × ℕ × ℕ} (h1 : p₀.1.s = 1) (kindAt offAt : ℕ → ℕ)
    {G : Type} (jbAt : ℕ → G) (mAt : ℕ → ℕ) (pc : ℕ) {p : CoreVisit.Of Wk × ℕ × ℕ}
    (hp : CoreReachedAt Wk Ev leafL nC carries p₀ p) (hk : kindAt (rootAt p.2.1 p.1.row.node) = 2) :
    (offAt (rootAt p.2.1 p.1.row.node), p.1.row.ρ, jbAt (rootAt p.2.1 p.1.row.node),
        mAt (rootAt p.2.1 p.1.row.node)) ∈
      coreStripSites Wk.inProgram Wk.outP carries (isLeafC leafL) kindAt offAt jbAt mAt
        (pc, p₀.1.row.node, p₀.2.1, p₀.1.row.ρ) :=
  visit_mem_coreStripSites Wk.inProgram Wk.outP carries (isLeafC leafL) kindAt offAt jbAt mAt
    (pc, p₀.1.row.node, p₀.2.1, p₀.1.row.ρ) (ts := (rootAt p.2.1 p.1.row.node, p.1.row.ρ, p.1.s))
    (coreVisitSites_of_reached h1 hp) hk

end Reached

end SymPlGH.Evaluation.Odd.Record
