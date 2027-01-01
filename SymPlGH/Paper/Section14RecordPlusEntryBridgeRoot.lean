module

public import SymPlGH.Paper.Section14RecordPlusEntryBridgeMatch
public import SymPlGH.Paper.Section14RecordPlusEntryBridgeSites

/-!
# The alternatives of the conversion from the node relation at the root (Lemma 14.37)

The sites of a match of the closed public and private expressions (`MatchAt`), as lists, are the site maps of the
comparison on the sites: the source of a private position (`srcFin`) and the forced value of a public variable
(`forcedFin`). The vanishing off the forced values and the match at the kept positions of `MatchAt` are then the
hypotheses `hZ` and `hW` of `privateAlternatives_of_sites`, which gives the alternatives of the conversion
(`privateAlternatives_of_match`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open Matrix SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen
open SymPlGH.Evaluation.Summation SymPlGH.UnitEquation SymPlGH.TwoSorted
open scoped BigOperators

attribute [local instance] SymPlGH.Evaluation.Odd.Record.Expr.labelsFintype

section Fins

variable {d : ℕ}

/-- The source of a private position, as a public variable. -/
def srcFin {M N : ℕ} (src : List (Option ℕ)) (j : Fin M) : Option (Fin N) :=
  (src[j.val]?).bind fun o => o.bind fun i => if h : i < N then some ⟨i, h⟩ else none

/-- The forced value of a public variable. -/
def forcedFin {N : ℕ} (forced : List (Option (Fin d))) (i : Fin N) : Option (Fin d) := (forced[i.val]?).bind id

theorem forcedOK_ofFn_iff {N : ℕ} (forced : List (Option (Fin d))) (hl : forced.length = N) (z : Fin N → Fin d) :
    ForcedOK forced (List.ofFn z) ↔ ∀ i c, forcedFin forced i = some c → z i = c := by
  constructor
  · intro h i c hc
    have hi : forced[i.val]? = some (some c) := by
      unfold forcedFin at hc
      cases hf : forced[i.val]? with
      | none => rw [hf] at hc; cases hc
      | some o => rw [hf] at hc; simp at hc; rw [hc]
    have := h i.val c hi
    rw [List.getElem?_ofFn] at this
    simpa [i.isLt] using this
  · intro h i c hi
    have hlt : i < N := by
      rw [← hl]
      by_contra hc
      rw [List.getElem?_eq_none (by omega)] at hi
      cases hi
    have := h ⟨i, hlt⟩ c (by simp [forcedFin, hi])
    rw [List.getElem?_ofFn]
    simp [hlt, this]

theorem map_filter_eq_filterMap' {α β : Type} (f : α → β) (p : α → Bool) :
    ∀ l : List α, (l.filter p).map f = l.filterMap fun x => if p x then some (f x) else none
  | [] => rfl
  | x :: l => by
      by_cases hx : p x
      · simp [List.filter_cons, hx, map_filter_eq_filterMap' f p l]
      · simp [List.filter_cons, hx, map_filter_eq_filterMap' f p l]

theorem zip_eq_finRange {α β : Type} (l : List α) (m : List β) (hl : m.length = l.length) :
    l.zip m = (List.finRange l.length).map fun j => (l[j.val], m[j.val]'(by omega)) := by
  apply List.ext_getElem (by simp [hl])
  intro k h₁ h₂
  simp

theorem keptPos_eq_keptIdx {N : ℕ} (src : List (Option ℕ)) (ps' : List ℕ) (hl : src.length = ps'.length)
    (hb : ∀ s ∈ src, ∀ i ∈ s, i < N) :
    keptPos src ps' = (keptIdx (srcFin (N := N) src : Fin ps'.length → Option (Fin N))).map fun j => ps'[j.val] := by
  rw [keptPos, zip_eq_finRange ps' src hl, keptIdx, List.filterMap_map, map_filter_eq_filterMap']
  refine List.filterMap_congr rfl fun j _ => ?_
  have hj : j.val < src.length := by omega
  have hb' := hb _ (List.getElem_mem hj)
  simp only [Function.comp_apply, srcFin, List.getElem?_eq_getElem hj, Option.bind_some]
  cases hs : src[j.val] with
  | none => simp
  | some i =>
      have := hb' i (by rw [hs]; rfl)
      simp [this]

theorem keptVals_eq_keptVal {N : ℕ} (src : List (Option ℕ)) (ps' : List ℕ) (hl : src.length = ps'.length)
    (hb : ∀ s ∈ src, ∀ i ∈ s, i < N) (z : Fin N → Fin d) :
    keptVals src (List.ofFn z) = keptVal (srcFin (N := N) src : Fin ps'.length → Option (Fin N)) z := by
  have hsrc : src = (List.finRange ps'.length).map fun j => src[j.val]'(by omega) := by
    apply List.ext_getElem (by simp [hl])
    intro k h₁ h₂
    simp
  rw [keptVals, keptVal]
  conv_lhs => rw [hsrc]
  rw [List.filterMap_map]
  refine List.filterMap_congr rfl fun j _ => ?_
  have hj : j.val < src.length := by omega
  have hb' := hb _ (List.getElem_mem hj)
  simp only [Function.comp_apply, srcFin, List.getElem?_eq_getElem hj, Option.bind_some]
  cases hs : src[j.val] with
  | none => simp
  | some i =>
      have := hb' i (by rw [hs]; rfl)
      simp [this, List.getElem?_ofFn]

end Fins

variable {Q : PlusData} {Ctx : Type} {cb : BitEncoding Ctx} {wsOf : Ctx → WordProgram}
  {cOf : Ctx → CExpr Q.R.signature}

/-- **The alternatives of the conversion from a match at the root**: the record being the root reading of the lifted
terms at the right lift `ρ₀`, a match of the closed public and private expressions on the sites `src`, `forced`, and a
conversion `φL` rejecting a public tuple exactly where a forced value is missing or the propagation `prop` fails, and
otherwise giving the site tuple, with the private expression vanishing where the propagation fails (`hUnone`) and off
the propagated values (`hUsome`). -/
theorem privateAlternatives_of_match (Xe : CompressedExpansion Q.R.signature) (wsPub : WordProgram)
    (cPub : CExpr Q.R.signature) (x : Ctx)
    (φL : Program (RecordEntryQuery Ctx Q.labels) (Option (List (Fin Q.labels))) (recordEntryQueryBits cb)
      (optionBitEncoding (listBitEncoding (finBitEncoding Q.labels))))
    {E : OExpr Q.R.signature [] []} {ps : List ℕ} (hE : CExpr.expandVars Q.X wsPub cPub = some (⟨[], [], E⟩, ps))
    {E' : OExpr Q.R.signature [] []} {ps' : List ℕ}
    (hE' : CExpr.expandVars Xe (wsOf x) (cOf x) = some (⟨[], [], E'⟩, ps'))
    {Λ : Type} [Fintype Λ] [DecidableEq Λ] {H : Type} [Group H]
    (A : RegAlgebra Λ Q.L.K) (dim : Fin Q.R.letters → ℕ) (σ : Fin Q.R.letters → H)
    (P : H → ∀ a, RefPassage Λ (Fin (dim a)) Q.L.K)
    (mat : ∀ k, Matrix (WordIdx dim (Q.R.signature.output k)) (WordIdx dim (Q.R.signature.input k)) Q.L.K)
    (Pi : H → Q.lists → Matrix (Λ × Λ) (Λ × Λ) Q.L.K)
    (Θ : H → ∀ a, Fin (Q.readers a) → Matrix (Λ × WordIdx dim [a]) (Λ × WordIdx dim [a]) Q.L.K)
    (comul : Matrix (Λ × Λ) Λ Q.L.K) (h ζ : Λ → Q.L.K) (ρ₀ : H)
    (hrec : ∀ (e : Expr Q.R.signature [] []) (ℓ : Expr.Labels Q.lists Q.readers e),
      Q.recOf e ℓ = Expr.readRoot (dim := dim) comul h ζ (Expr.liftTerm A dim σ P mat Pi Q.readers Θ ρ₀ e ℓ))
    (src : List (Option ℕ)) (forced : List (Option (Fin Q.labels)))
    (hm : MatchAt A dim σ P mat Pi Q.readers Θ Q.code Q.readers_le Q.X Xe wsPub (wsOf x) cPub (cOf x) src forced)
    (prop : (Fin ps.length → Fin Q.labels) → Option (Fin ps'.length → Fin Q.labels))
    (hφ : ∀ z : Fin ps.length → Fin Q.labels, φL.run (x, List.ofFn z) =
      if ∀ i c, forcedFin forced i = some c → z i = c then
        (prop z).map fun w => List.ofFn (siteTuple (srcFin src) z w) else none)
    (hUnone : ∀ z : Fin ps.length → Fin Q.labels, (∀ i c, forcedFin forced i = some c → z i = c) → prop z = none →
      liftSum A dim σ P mat Pi Q.readers Θ Q.code Q.readers_le ρ₀ E'
        ((keptIdx (srcFin (N := ps.length) src : Fin ps'.length → Option (Fin ps.length))).map fun j => ps'[j.val])
        (keptVal (srcFin (N := ps.length) src : Fin ps'.length → Option (Fin ps.length)) z) = 0)
    (hUsome : ∀ (z : Fin ps.length → Fin Q.labels) w, (∀ i c, forcedFin forced i = some c → z i = c) →
      prop z = some w → ∀ t : Fin ps'.length → Fin Q.labels,
        (∀ j i, srcFin src j = some i → t j = z i) → (∃ j, srcFin (N := ps.length) src j = none ∧ t j ≠ w j) →
        liftSum A dim σ P mat Pi Q.readers Θ Q.code Q.readers_le ρ₀ E' ps' (List.ofFn t) = 0) :
    PrivateAlternatives (wsOf := wsOf) (cOf := cOf) Xe wsPub cPub x φL hE := by
  obtain ⟨E₂, ps₂, hE₂, hls, hlf, hb, H⟩ := hm E ps hE
  rw [hE'] at hE₂
  simp only [Option.some.injEq, Prod.mk.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at hE₂
  obtain ⟨rfl, rfl⟩ := hE₂
  refine privateAlternatives_of_sites Xe wsPub cPub x φL hE hE' A dim σ P mat Pi Θ comul h ζ ρ₀ hrec
    (srcFin src) (forcedFin forced) prop hφ (fun z hz => ?_) (fun z hz => ?_) hUnone hUsome
  · have hn : ¬ ForcedOK forced (List.ofFn z) := by
      rw [forcedOK_ofFn_iff forced hlf]
      push Not
      exact hz
    exact (H (List.ofFn z) (by simp)).1 hn ρ₀
  · have hy : ForcedOK forced (List.ofFn z) := (forcedOK_ofFn_iff forced hlf z).mpr hz
    have := (H (List.ofFn z) (by simp)).2 hy ρ₀
    rw [this, keptPos_eq_keptIdx src ps' hls hb, keptVals_eq_keptVal src ps' hls hb]

end SymPlGH.Paper.Section14Record
