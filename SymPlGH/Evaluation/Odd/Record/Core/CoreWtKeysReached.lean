module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreSitesVisits
public import SymPlGH.Evaluation.Odd.Record.Core.CoreStripSites
public import SymPlGH.Evaluation.Odd.Record.Core.CoreWtKeysP

/-!
# The keys of the word tables of the cores are read at reached word subdivisions

Lemmas 14.36 and 14.37. A key of the segment of the word tables of the island cores other than the
closing key of a core is a listed word subdivision of a core (`coreWtKeysProgram_mem_sites`), and every listed word
subdivision of the walk of a core from a start with the twist `1` is read at the root token of a reached visit of the
kind `2`: its offset, its right lift, its datum and its length are those of the visit (`coreStripSites_reached`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct (CExpr)
open EvenProg (rootAt)

section Keys

variable {H G X : Type} {E : Type} {eE : BitEncoding E} {eX : BitEncoding X} {eK : BitEncoding (ℕ × H × G × ℕ)}

/-- **A key other than the closing key is a listed site of a core.** -/
theorem coreWtKeysProgram_mem_sites (coresP : Program E (List X) eE (listBitEncoding eX))
    (sitesP : Program (X × E) (List (ℕ × H × G × ℕ)) (prodBitEncoding eX eE) (listBitEncoding eK))
    (dummy : ℕ × H × G × ℕ) (e : E) {a : ℕ × H × G × ℕ} (ha : a ∈ (coreWtKeysProgram coresP sitesP dummy).run e)
    (h0 : a.1 ≠ dummy.1) : ∃ y ∈ coresP.run e, a ∈ sitesP.run (y, e) := by
  rw [coreWtKeysProgram_run] at ha
  obtain ⟨y, hy, h⟩ := List.mem_flatMap.mp ha
  rcases List.mem_append.mp h with h | h
  · exact ⟨y, hy, h⟩
  · exact absurd (by rw [List.mem_singleton.mp h]) h0

end Keys

section Reached

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {readers : Fin n → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {N q : ℕ}
  {Wk : CoreWalk R S H d mv (Fin N → Fin q)} {Ev : CoreEval Wk M hsize Λ val} {leafL : ℕ → Bool} {nC : ℕ}
  {carries : Fin S.coupons → Bool}

/-- **A listed word subdivision of the walk of a core is read at a reached visit** (Lemmas 14.36 and 14.37): from a
start with the twist `1`, every entry of the list of the word subdivisions of the core is the entry of the root token
of a reached visit of the kind `2`, with the right lift of the visit. -/
theorem coreStripSites_reached {p₀ : CoreVisit.Of Wk × ℕ × ℕ} (h1 : p₀.1.s = 1) (kindAt offAt : ℕ → ℕ) {G : Type}
    (jbAt : ℕ → G) (mAt : ℕ → ℕ) (pc : ℕ) {ent : ℕ × H × G × ℕ}
    (hent : ent ∈ coreStripSites Wk.inProgram Wk.outP carries (isLeafC leafL) kindAt offAt jbAt mAt
      (pc, p₀.1.row.node, p₀.2.1, p₀.1.row.ρ)) :
    ∃ p, CoreReachedAt Wk Ev leafL nC carries p₀ p ∧ kindAt (rootAt p.2.1 p.1.row.node) = 2 ∧
      ent = (offAt (rootAt p.2.1 p.1.row.node), p.1.row.ρ, jbAt (rootAt p.2.1 p.1.row.node),
        mAt (rootAt p.2.1 p.1.row.node)) := by
  obtain ⟨ts, hts, hk, rfl⟩ := mem_coreStripSites Wk.inProgram Wk.outP carries (isLeafC leafL) kindAt offAt jbAt mAt _ hent
  obtain ⟨p, hp, hr, hl, -⟩ := coreVisitSites_reached (Ev := Ev) (nC := nC) h1 hts
  exact ⟨p, hp, by rw [hr]; exact hk, by rw [hr, hl]⟩

end Reached

end SymPlGH.Evaluation.Odd.Record
